import VerifiedTalmud.Catalog
/-! 42b:1–2. The school of Rabbi Yishmael counts eighteen and no more. The school holds that a tereifa may live, so survival does not help; it must follow Rabbi Shimon ben Elazar, who calls the animal fit. -/
namespace Talmud.EighteenTereifotAndTheLeg
open Catalog

def paragraph1 : List String := ["בשלמא", "לתנא", "דידן", "דתנא", "תנא", "ודשייר", "אתיא", "בזה", "הכלל", "אלא", "לתנא", "דבי", "ר'", "ישמעאל", "דאמר", "י\"ח", "טרפות", "ותו", "ליכא", "והא", "איכא", "בהמה", "שנחתכו", "רגליה", "מן", "הארכובה", "ולמעלה", "טרפה", "סבר", "ליה", "כרבי", "שמעון", "בן", "אלעזר", "דאמר", "יכולה", "היא", "ליכוות", "ולחיות"]
def paragraph2 : List String := ["אע\"ג", "דיכולה", "ליכוות", "ולחיות", "למאן", "קאמר", "לתנא", "דבי", "רבי", "ישמעאל", "תנא", "דבי", "ר'", "ישמעאל", "טרפה", "חיה", "ס\"ל", "אלא", "סבר", "לה", "כר\"ש", "בן", "אלעזר", "דאמר", "כשרה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev listed (schoolCount extra : Nat) : Nat := schoolCount + extra
abbrev tereifa (canLive tereifaMayLive shimonSaysFit : Bool) := !shimonSaysFit && (!canLive || tereifaMayLive)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 30).take 4 = ["כרבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 9 = ["והא", "איכא", "בהמה", "שנחתכו", "רגליה", "מן", "הארכובה", "ולמעלה", "טרפה"]) ∧
    (listed 18 1 = 19) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 53).take 2 = ["טרפה", "חיה"]) ∧
    (tereifa true true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.EighteenTereifotAndTheLeg
