import VerifiedTalmud.Catalog
/-! 78a:7–8. As the tanna taught before Rav Sheshet: when the first blow lacked lethal force, the second who killed is liable. The second flag marks the emended reading. The first flag marks a lethal first blow, the second the emended reading. In 78a:8 the Gemara emends: even when the first blow could kill, the second is liable; the unattributed ruling follows Rabbi Yehuda ben Beteira (not named here: the catalog has two identical entries). -/
namespace Talmud.SecondAssailantAfterAWeakBlow
open Catalog

def paragraph7 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "ואיש", "כי", "יכה", "כל", "נפש", "אדם", "להביא", "המכה", "את", "חבירו", "ואין", "בו", "כדי", "להמית", "ובא", "אחר", "והמיתו", "שהוא", "חייב"]
def paragraph8 : List String := ["אין", "בו", "כדי", "להמית", "פשיטא", "אלא", "יש", "בו", "כדי", "להמית", "ובא", "אחר", "והמיתו", "שהוא", "חייב", "וסתמא", "כרבי", "יהודה", "בן", "בתירא"]

def words : List String := paragraph7 ++ paragraph8
abbrev secondLiable (firstLethal emended : Bool) : Bool := !firstLethal || emended

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["דרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 9 = ["ואין", "בו", "כדי", "להמית", "ובא", "אחר", "והמיתו", "שהוא", "חייב"]) ∧
    (secondLiable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 30).take 9 = ["יש", "בו", "כדי", "להמית", "ובא", "אחר", "והמיתו", "שהוא", "חייב"]) ∧
    (secondLiable true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SecondAssailantAfterAWeakBlow
