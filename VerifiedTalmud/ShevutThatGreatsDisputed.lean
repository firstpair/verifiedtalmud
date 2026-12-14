import VerifiedTalmud.Catalog
/-! 16b:11–12. Rabbi Yoḥanan, cited by Rav Shemen bar Abba, notes that placing hands on a Festival is forbidden only as a shevut, yet the leaders of the generation disputed it. The first flag is that the rule is only a shevut; the second that it touches a mitzva. He needed it for a shevut involving a mitzva, which one might have thought could be set aside. -/
namespace Talmud.ShevutThatGreatsDisputed
open Catalog

def paragraph11 : List String := ["אמר", "רב", "שמן", "בר", "אבא", "א\"ר", "יוחנן", "לעולם", "אל", "תהא", "שבות", "קלה", "בעיניך", "שהרי", "סמיכה", "אינה", "אלא", "משום", "שבות", "ונחלקו", "בה", "גדולי", "הדור"]
def paragraph12 : List String := ["פשיטא", "שבות", "מצוה", "אצטריכא", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev weighty (onlyShevut forMitzva : Bool) := onlyShevut && forMitzva

def inPassage (p : Person) : Bool :=
  if p = «rav-shemen-bar-abba» then decide ((words.drop 0).take 5 = ["אמר", "רב", "שמן", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 16 = ["לעולם", "אל", "תהא", "שבות", "קלה", "בעיניך", "שהרי", "סמיכה", "אינה", "אלא", "משום", "שבות", "ונחלקו", "בה", "גדולי", "הדור"]) ∧
    (weighty true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["פשיטא", "שבות", "מצוה", "אצטריכא", "ליה"]) ∧
    (weighty s true = s ∧ weighty s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShevutThatGreatsDisputed
