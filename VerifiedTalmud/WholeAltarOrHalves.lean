import VerifiedTalmud.Catalog
/-! 58a:5–7. The first flag selects Rabbi Yosei’s view, the second a burnt offering, the third the northern half of the altar. Rabbi Yosei: the whole altar for each; Rabbi Yosei son of Rabbi Yehuda: half for burnt offerings and half for peace offerings. The flags are as above. If the whole were fit for the burnt offering, it would surely be fit for peace offerings, so the verse must divide it. In the model, fitness everywhere for the burnt offering entails it for the peace offering. -/
namespace Talmud.WholeAltarOrHalves
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "הכי", "קאמר", "רבי", "יוחנן", "שניהם", "מקרא", "אחד", "דרשו", "(שמות", "כ,", "כ)", "וזבחת", "עליו", "את", "עולותיך", "ואת", "שלמיך"]
def paragraph6 : List String := ["ר'", "יוסי", "סבר", "כולו", "לעולה", "וכולו", "לשלמים", "ורבי", "יוסי", "בר'", "יהודה", "סבר", "חציו", "לעולה", "וחציו", "לשלמים"]
def paragraph7 : List String := ["דאי", "ס\"ד", "כולו", "לעולה", "כשר", "השתא", "כולו", "לעולה", "כשר", "כולו", "לשלמים", "מיבעיא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fitOn (yose burnt north : Bool) := yose || (burnt == north)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["הכי", "קאמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 3 = ["יוסי", "סבר", "כולו"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 27).take 4 = ["יוסי", "בר'", "יהודה", "סבר"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 21).take 5 = ["סבר", "כולו", "לעולה", "וכולו", "לשלמים"]) ∧
    (fitOn true b n = true ∧ fitOn false true false = false ∧ fitOn false false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence (y n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 40).take 7 = ["השתא", "כולו", "לעולה", "כשר", "כולו", "לשלמים", "מיבעיא"]) ∧
    ((fitOn y true true = true ∧ fitOn y true false = true) → fitOn y false n = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases n <;> decide

end Talmud.WholeAltarOrHalves
