import VerifiedTalmud.Catalog
/-! 16b:6–7. No one as precise as he could be found. Rav Aḥa and Ravina, who act in the story, are not identified. The first flag marks that it counts as a creeping thing of the earth, the second that it was eaten. -/
namespace Talmud.NegligentTeacherRestored
open Catalog

def paragraph6 : List String := ["כי", "הא", "דההוא", "מקרי", "דרדקי", "דהוה", "פשע", "בינוקי", "אדריה", "רב", "אחא", "ואהדריה", "רבינא", "דלא", "אשתכח", "דדייק", "כוותיה:"]
def paragraph7 : List String := ["והאוכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "וכו':", "אמר", "רב", "יהודה", "האי", "מאן", "דאכל", "ביניתא", "דבי", "כרבא", "מלקינן", "ליה", "משום", "(ויקרא", "יא,", "כט)", "שרץ", "השורץ", "על", "הארץ", "ההוא", "דאכל", "ביניתא", "דבי", "כרבא", "ונגדיה", "רב", "יהודה"]

def words : List String := paragraph6 ++ paragraph7
abbrev dismissed (negligent irreplaceable : Bool) := negligent && !irreplaceable
abbrev liable (creepingThing eaten : Bool) := creepingThing && eaten

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 4 = ["דלא", "אשתכח", "דדייק", "כוותיה:"]) ∧
    (dismissed true i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 47).take 3 = ["ונגדיה", "רב", "יהודה"]) ∧
    (liable c e = true ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.NegligentTeacherRestored
