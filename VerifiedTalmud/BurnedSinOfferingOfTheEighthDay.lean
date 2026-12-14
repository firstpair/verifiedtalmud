import VerifiedTalmud.Catalog
/-! 101a:2–4. “For so I am commanded” means: eat it in acute mourning; the second flag, their mourning, does not cancel the command. The second baraita, that it was burned due to acute mourning, follows the Tanna written ר"נ; on Rabbi Yehuda’s view, the second flag, mourning was not the reason. Neither abbreviated Tanna is named. -/
namespace Talmud.BurnedSinOfferingOfTheEighthDay
open Catalog

def paragraph2 : List String := ["תנו", "רבנן", "(ויקרא", "י,", "יג)", "כי", "כן", "צויתי", "כאשר", "צויתי", "כאשר", "צוה", "ה'", "כי", "כן", "צויתי", "באנינות", "יאכלוה", "כאשר", "צויתי", "בשעת", "מעשה", "אמר", "להן", "כאשר", "צוה", "ה'", "לא", "מאליי", "אני", "אומר"]
def paragraph3 : List String := ["ורמינהי", "מפני", "אנינות", "נשרפה", "לכך", "נאמר", "כאלה"]
def paragraph4 : List String := ["אמר", "שמואל", "לא", "קשיא", "הא", "ר\"י", "הא", "ר\"נ"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev eatInMourning (commanded acuteMourning : Bool) := commanded
abbrev burnedForMourning (nehemiahView yehudaView : Bool) := nehemiahView && !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 38).take 4 = ["אמר", "שמואל", "לא", "קשיא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 5 = ["כי", "כן", "צויתי", "באנינות", "יאכלוה"]) ∧
    (eatInMourning true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 3 = ["מפני", "אנינות", "נשרפה"]) ∧
    (burnedForMourning n false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BurnedSinOfferingOfTheEighthDay
