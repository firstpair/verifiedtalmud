import VerifiedTalmud.Catalog
/-! 6b:33. The first flag marks Rabbi Abbahu’s view, the second that one gladdens the groom. It is as if he brought a thanks offering, from “those who bring a thanks offering to the House of the Lord”. The first flag marks Rav Naḥman bar Yitzḥak’s view, the second that one gladdens the groom. It is as if he rebuilt one of the ruins of Jerusalem. -/
namespace Talmud.RewardForGladdeningTheGroom
open Catalog

def words : List String := ["רבי", "אבהו", "אמר", "כאילו", "הקריב", "תודה", "שנאמר", "(ירמיהו", "לג,", "יא)", "מביאים", "תודה", "בית", "ה'", "רב", "נחמן", "בר", "יצחק", "אמר", "כאילו", "בנה", "אחת", "מחורבות", "ירושלים", "שנאמר", "(ירמיהו", "לג,", "יא)", "כי", "אשיב", "את", "שבות", "הארץ", "כבראשונה", "אמר", "ה':"]

abbrev likeOffering (abbahu gladdens : Bool) : Bool := abbahu && gladdens
abbrev likeRebuilding (nachman gladdens : Bool) : Bool := nachman && gladdens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["רבי", "אבהו", "אמר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 6 = ["רבי", "אבהו", "אמר", "כאילו", "הקריב", "תודה"]) ∧
    (likeOffering true true = true ∧ likeOffering a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 5 = ["כאילו", "בנה", "אחת", "מחורבות", "ירושלים"]) ∧
    (likeRebuilding true true = true ∧ likeRebuilding n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RewardForGladdeningTheGroom
