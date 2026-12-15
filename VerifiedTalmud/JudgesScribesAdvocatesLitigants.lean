import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:10–11. The first flag marks hands defiled with blood, the second judges who take bribes in their hands. Rabbi Elazar ben Malai, in Reish Lakish’s name, reads the hands as such judges. The catalog entry rabbi-elazar-b-malai is used for ר"א בן מלאי. Judges, their scribes, their advocates and the litigants: four groups, one for each clause of Isaiah 59:3. -/
namespace Talmud.JudgesScribesAdvocatesLitigants
open Catalog

def paragraph10 : List String := ["אמר", "ר\"א", "בן", "מלאי", "משום", "ר\"ל", "מאי", "דכתיב", "(ישעיהו", "נט,", "ג)", "כי", "כפיכם", "נגואלו", "בדם", "ואצבעותיכם", "בעון", "שפתותיכם", "דברו", "שקר", "לשונכם", "עולה", "תהגה"]
def paragraph11 : List String := ["כי", "כפיכם", "נגואלו", "בדם", "אלו", "הדיינין", "ואצבעותיכם", "בעון", "אלו", "סופרי", "הדיינין", "שפתותיכם", "דברו", "שקר", "אלו", "עורכי", "הדיינין", "לשונכם", "עולה", "תהגה", "אלו", "בעלי", "דינין"]

def words : List String := paragraph10 ++ paragraph11
abbrev blamed (handsDefiled takeBribes : Bool) : Bool := handsDefiled && takeBribes
abbrev groups (judges scribes advocates litigants : Nat) : Nat := judges + scribes + advocates + litigants

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-malai» then decide ((words.drop 1).take 3 = ["ר\"א", "בן", "מלאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-malai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 2 = ["אלו", "הדיינין"]) ∧
    (blamed true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Nat) :
    (inPassage «rabbi-elazar-b-malai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 3 = ["אלו", "בעלי", "דינין"]) ∧
    (l = 1 → groups 1 1 1 l = 4) := by
  refine ⟨by decide, ?_⟩
  unfold groups
  omega

end Talmud.JudgesScribesAdvocatesLitigants
