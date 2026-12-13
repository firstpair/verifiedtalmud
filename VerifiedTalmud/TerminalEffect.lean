import VerifiedTalmud.Catalog

namespace Talmud.TerminalEffect
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:7:1.
MODELING: In the two listed family configurations, count attempted subsequent acts after a valid ḥalitza. Only one terminal release counts per independent chain. -/

def terminalEffect (oneBrother : Nat) (twoBrothers : Nat) (later : Nat) (counted : Nat) (attempts : Nat) := counted=oneBrother+twoBrothers ∧ attempts=oneBrother+twoBrothers+later

theorem criterion (oneBrother : Nat) (twoBrothers : Nat) (later : Nat) (counted : Nat) (attempts : Nat) (h : terminalEffect oneBrother twoBrothers later counted attempts) : attempts-counted=later := by
  unfold terminalEffect at *
  grind

theorem consequence (oneBrother : Nat) (twoBrothers : Nat) (later : Nat) (counted : Nat) (attempts : Nat) : terminalEffect (oneBrother+1) twoBrothers later counted attempts ↔ terminalEffect oneBrother (twoBrothers+1) later counted attempts := by
  unfold terminalEffect at *
  grind

end Talmud.TerminalEffect
