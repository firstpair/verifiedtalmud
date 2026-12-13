import VerifiedTalmud.Catalog
/-! 127a:17. TEXT The mirrored wording in the two clauses of a reported explanation by Rabbi Shimon the Pious. -/
namespace Talmud.MirroredPhrase
open Catalog

def lines : List String := ["וכשבאתי", "לפני", "ר'", "שמעון", "החסיד", "אמר", "לי", "אמר", "הקב\"ה", "הם", "הביאו", "בריה", "שלא", "בראתי", "בעולמי", "אף", "אני", "אביא", "עליהם", "בריה", "שלא", "בראתי", "בעולמי"]

def echoAt (p : Person) (n : Nat) :=
  p = «rebbi-simeon-the-pious» ∧ (lines.drop 11).take n = (lines.drop 19).take n

theorem echo : echoAt «rebbi-simeon-the-pious» 4 ∧ (lines.drop 19).length = 4 := by
  unfold echoAt
  decide

theorem maximal (n : Nat) : echoAt «rebbi-simeon-the-pious» n ↔ n ≤ 4 := by
  constructor
  · intro e
    have h := congrArg List.length e.2
    have k : lines.length = 23 := by decide
    simp [k] at h
    omega
  · intro h
    have := congrArg (List.take n) echo.1.2
    exact ⟨rfl,by simpa [List.take_take,Nat.min_eq_left h,Nat.min_eq_right h] using this⟩

end Talmud.MirroredPhrase
