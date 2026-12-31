import Teorema3957EquivalenciaPuente

namespace MILO.T3

theorem motor1_ida_equivalencia {DatosN3 : Type*} (numero : DatosN3 → ℕ)
    (Matriz Residuo : DatosN3 → Prop) (desdeMatriz : ∀ s, Matriz s)
    (h : ∀ s, numero s = 3 → Matriz s → False) :
    ∀ s, numero s = 3 → Residuo s → False :=
  fun s n _ => h s n (desdeMatriz s)

theorem motor2_vuelta_equivalencia {DatosN3 : Type*} (numero : DatosN3 → ℕ)
    (Matriz Residuo : DatosN3 → Prop) (parcialNecesaria : ∀ s, numero s = 3 → Residuo s)
    (h : ∀ s, numero s = 3 → Residuo s → False) :
    ∀ s, numero s = 3 → Matriz s → False :=
  fun s n _ => h s n (parcialNecesaria s n)

theorem motor3_transporte_cierre {P Q : Prop} (heq : P ↔ Q) (hq : Q) : P :=
  heq.mpr hq

theorem teorema_maestro_3957 {DatosN3 : Type*} (numero : DatosN3 → ℕ)
    (Matriz Residuo : DatosN3 → Prop)
    (desdeMatriz : ∀ s, Matriz s)
    (parcialNecesaria : ∀ s, numero s = 3 → Residuo s) :
    (∀ s, numero s = 3 → Matriz s → False) ↔ (∀ s, numero s = 3 → Residuo s → False) :=
  equivalenciaPuente numero Matriz Residuo desdeMatriz parcialNecesaria

#print axioms equivalenciaPuente
#print axioms motor1_ida_equivalencia
#print axioms motor2_vuelta_equivalencia
#print axioms motor3_transporte_cierre
#print axioms teorema_maestro_3957

end MILO.T3
