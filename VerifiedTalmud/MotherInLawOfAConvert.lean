import VerifiedTalmud.Catalog
/-! 58a:5–6. The first flag says both reports state the view of one tanna; the second that their rulings differ, as they do here: one permits her and the other forbids her. He assigns the two reports to Rabbi Meir as reported by Rabbi Eliezer and as reported by Rabbi Akiva, whose names are abbreviated here. With different tannaitic sources the differing rulings no longer conflict. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus, Rabbi Akiva’s colleague. -/
namespace Talmud.MotherInLawOfAConvert
open Catalog

def paragraph5 : List String := ["נשא", "אשה", "ובתה", "כונס", "אחת", "ומוציא", "אחת", "ולכתחילה", "לא", "יכנוס", "מתה", "אשתו", "מותר", "בחמותו", "ואיכא", "דאמרי", "אסור", "בחמותו"]
def paragraph6 : List String := ["אמר", "רב", "יהודה", "לא", "קשיא", "הא", "ר\"מ", "אליבא", "דר'", "אליעזר", "והא", "ר\"מ", "אליבא", "דר\"ע"]

def words : List String := paragraph5 ++ paragraph6
abbrev versionsConflict (sameTanna rulingsDiffer : Bool) := sameTanna && rulingsDiffer

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 5 = ["אמר", "רב", "יהודה", "לא", "קשיא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 2 = ["אליעזר", "והא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 8 = ["מתה", "אשתו", "מותר", "בחמותו", "ואיכא", "דאמרי", "אסור", "בחמותו"]) ∧
    (versionsConflict s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 5 = ["אמר", "רב", "יהודה", "לא", "קשיא"]) ∧
    (versionsConflict false d = false ∧ (versionsConflict s d = true → s = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.MotherInLawOfAConvert
