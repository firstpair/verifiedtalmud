import VerifiedTalmud.Catalog
/-! 74b:10–11. The first flag marks that the tereifa is known, the second that it was mixed in. If it is known it can simply be taken out; if it is not known, how was the mixing known? The flags mark that each animal’s skin is pierced. An animal pierced by a thorn, which is fit, was mixed with one clawed by a wolf, which is a tereifa; both are pierced, so they cannot be told apart. -/
namespace Talmud.ThornHoleOrWolfClaw
open Catalog

def paragraph10 : List String := ["הרובע", "והנרבע", "כו':", "בשלמא", "כולהו", "לא", "ידיע", "אלא", "האי", "טריפה", "היכי", "דמי", "אי", "ידיע", "ליה", "ליתי", "ולישקליה", "אי", "לא", "ידע", "ליה", "מנא", "ידע", "דאיערב"]
def paragraph11 : List String := ["אמרי", "דבי", "רבי", "ינאי", "הכא", "במאי", "עסקינן", "כגון", "דאיערב", "נקובת", "הקוץ", "בדרוסת", "הזאב"]

def words : List String := paragraph10 ++ paragraph11
abbrev problem (known mixed : Bool) : Bool := !known && mixed
abbrev confused (aPierced bPierced : Bool) : Bool := aPierced && bPierced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 25).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem textualCase (k m : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 5 = ["אי", "ידיע", "ליה", "ליתי", "ולישקליה"]) ∧
    (problem true m = false ∧ (problem k m = true ↔ k = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 33).take 4 = ["נקובת", "הקוץ", "בדרוסת", "הזאב"]) ∧
    (confused true true = true ∧ (confused a b = true → a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThornHoleOrWolfClaw
