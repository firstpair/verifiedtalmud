import VerifiedTalmud.Catalog
/-! 18a:7. In Rabbi Akiva’s argument the first and seventh days already have explicit provisions. Exactly the intervening days remain for the additional verse. The first and last possible remaining days differ by at most four. This bounds the inclusive interval addressed by the argument at five days. -/
namespace Talmud.AkivaEliminatesTheFestivalEndpoints
open Catalog

def words : List String := ["תניא", "אידך", "(ויקרא", "כג,", "ז)", "כל", "מלאכת", "עבודה", "לא", "תעשו", "לימד", "על", "חולו", "של", "מועד", "שאסור", "בעשיית", "מלאכה", "דברי", "ר'", "יוסי", "הגלילי", "רבי", "עקיבא", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "כג,", "ד)", "אלה", "מועדי", "ה'", "וגו'", "במה", "הכתוב", "מדבר", "אם", "בראשון", "הרי", "כבר", "נאמר", "שבתון", "אם", "בשביעי", "הרי", "כבר", "נאמר", "שבתון", "הא", "אין", "הכתוב", "מדבר", "אלא", "בחולו", "של", "מועד", "ללמדך", "שאסור", "בעשיית", "מלאכה"]

def unassigned (d : Nat) := 1 ≤ d ∧ d ≤ 7 ∧ d ≠ 1 ∧ d ≠ 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 22).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 12 = ["אם", "בראשון", "הרי", "כבר", "נאמר", "שבתון", "אם", "בשביעי", "הרי", "כבר", "נאמר", "שבתון"] ∧
     (words.drop 52).take 8 = ["הא", "אין", "הכתוב", "מדבר", "אלא", "בחולו", "של", "מועד"]) ∧
    (unassigned d ↔ 2 ≤ d ∧ d ≤ 6) := by
  refine ⟨by decide, ?_⟩
  unfold unassigned
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 52).take 12 = ["הא", "אין", "הכתוב", "מדבר", "אלא", "בחולו", "של", "מועד", "ללמדך", "שאסור", "בעשיית", "מלאכה"]) ∧
    (unassigned a → unassigned b → b ≤ a + 4) := by
  refine ⟨by decide, ?_⟩
  unfold unassigned
  omega

end Talmud.AkivaEliminatesTheFestivalEndpoints
