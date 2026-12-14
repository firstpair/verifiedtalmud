import VerifiedTalmud.Catalog
/-! 94b:2. To a karmelit, where carrying is prohibited by rabbinic law only, and not to the public domain. Rabbi Yoḥanan, brother of Mar son of Rabbana, who challenges him, has no catalog entry. He says the ruling stands even for Rabbi Yehuda, because human dignity sets the rabbinic prohibition aside. -/
namespace Talmud.CorpseCarriedToKarmelit
open Catalog

def words : List String := ["ההוא", "שכבא", "דהוה", "בדרוקרא", "שרא", "רב", "נחמן", "בר", "יצחק", "לאפוקיה", "לכרמלית", "א\"ל", "רבי", "יוחנן", "אחוה", "דמר", "בריה", "דרבנא", "לרב", "נחמן", "בר", "יצחק", "כמאן", "כר\"ש", "אימר", "דפטר", "ר\"ש", "מחיוב", "חטאת", "איסורא", "דרבנן", "מיהא", "איכא", "א\"ל", "האלהים", "דעיילת", "ביה", "את", "ואפילו", "לר'", "יהודה", "(שרי)", "דמי", "קאמינא", "לרה\"ר", "לכרמלית", "קאמינא", "גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]

abbrev permitted (rabbinicOnly dignityAtStake : Bool) : Bool := rabbinicOnly && dignityAtStake

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 4).take 5 = ["שרא", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 3 = ["ואפילו", "לר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["שרא", "רב", "נחמן", "בר", "יצחק", "לאפוקיה", "לכרמלית"]) ∧
    (permitted true true = true ∧ permitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 8 = ["גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]) ∧
    (permitted r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CorpseCarriedToKarmelit
