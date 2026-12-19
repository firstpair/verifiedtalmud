import VerifiedTalmud.Catalog
/-! 161b:5. Rav Yitzḥak bar Yosef reports Rabbi Yoḥanan. Assume each validation refers to a distinct actual erasure. A single omission violates completeness. Rav Amram at 162a:1 excludes new information there. Encode the available clauses as a list. Replacing the final line cannot change which clauses may be relied on. -/
namespace Talmud.ErasuresAndTheLastLine
open Catalog

def words : List String := ["א\"ר", "יצחק", "בר", "יוסף", "אמר", "ר'", "יוחנן", "כל", "המחקין", "כולן", "צריך", "שיכתוב", "ודין", "קיומיהון", "וצריך", "שיחזור", "מענינו", "של", "שטר", "בשיטה", "אחרונה", "מאי", "טעמא"]

def context162ap1 : List String := ["אמר", "רב", "עמרם", "לפי", "שאין", "למדין", "משיטה", "אחרונה"]
def accounted (erasures validated : Nat) := erasures = validated
def usable (body _lastLine : List Nat) := body

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "כל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["כל", "המחקין", "כולן", "צריך", "שיכתוב", "ודין", "קיומיהון"]) ∧
    ((context162ap1.drop 3).take 5 = ["לפי", "שאין", "למדין", "משיטה", "אחרונה"] ∧ (¬ accounted (n+1) n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold accounted
  omega

theorem consequence (body repeatLine novelLine : List Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 9 = ["וצריך", "שיחזור", "מענינו", "של", "שטר", "בשיטה", "אחרונה", "מאי", "טעמא"]) ∧
    ((context162ap1.drop 3).take 5 = ["לפי", "שאין", "למדין", "משיטה", "אחרונה"] ∧ (usable body repeatLine = usable body novelLine)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ErasuresAndTheLastLine
