import VerifiedTalmud.Catalog
/-! 75a:5–6. The flags mark a ruling he taught in our Mishna and one of the listed exceptions. Rabba bar bar Ḥana citing Rabbi Yoḥanan: wherever he taught in our Mishna the halakha follows him, except in the listed cases. He is Rabban Shimon ben Gamliel of the Mishna (written רשב״ג). The numbers count each exception: the guarantor, Tzaidan, and the late evidence, three in all. -/
namespace Talmud.HalakhaFollowsRabbanShimonExceptThree
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כל", "מקום", "ששנה", "רשב\"ג", "במשנתינו", "הלכה", "כמותו", "חוץ", "מערב", "וצידן"]
def paragraph6 : List String := ["וראיה", "אחרונה"]

def words : List String := paragraph5 ++ paragraph6
abbrev followsRsg (inOurMishna exception : Bool) := inOurMishna && !exception
abbrev exceptions (guarantor tzaidan lastEvidence : Nat) : Nat := guarantor + tzaidan + lastEvidence

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 7 = ["כל", "מקום", "ששנה", "רשב\"ג", "במשנתינו", "הלכה", "כמותו"]) ∧
    (followsRsg true false = true ∧ followsRsg m true = false ∧ followsRsg false e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (g t l : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 2 = ["וראיה", "אחרונה"]) ∧
    (g = 1 → t = 1 → l = 1 → exceptions g t l = 3) := by
  refine ⟨by decide, ?_⟩
  unfold exceptions
  omega

end Talmud.HalakhaFollowsRabbanShimonExceptThree
