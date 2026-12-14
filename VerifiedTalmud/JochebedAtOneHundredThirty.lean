import VerifiedTalmud.Catalog
/-! 120a:2–3. She was born as Israel entered Egypt; they stayed two hundred and ten years and Moses was eighty at the Exodus. Verb 0 is “took”, 1 “took back”. Amram remarried her with a new wedding, seating her in a palanquin while Aaron and Miriam sang, so the verse says “took”. -/
namespace Talmud.JochebedAtOneHundredThirty
open Catalog

def paragraph2 : List String := ["לידתה", "במצרים", "והורתה", "שלא", "במצרים", "ואמאי", "קרו", "לה", "בת", "אמר", "רב", "יהודה", "בר", "זבידא", "מלמד", "שנולדו", "בה", "סימני", "נערות", "נתעדן", "הבשר", "נתפשטו", "הקמטין", "וחזר", "היופי", "למקומו"]
def paragraph3 : List String := ["ויקח", "ויחזור", "מיבעי", "ליה", "אמר", "רב", "יהודה", "בר", "זבידא", "מלמד", "שעשה", "לה", "מעשה", "לקוחין", "הושיבה", "באפריון", "ואהרן", "ומרים", "משוררים", "לפניה", "ומלאכי", "שרת", "אומרים", "(תהלים", "קיג,", "ט)", "אם", "הבנים", "שמחה"]

def words : List String := paragraph2 ++ paragraph3
abbrev ageAtMoses (sojourn mosesAtExodus : Nat) : Nat := sojourn - mosesAtExodus
abbrev verbUsed (remarried newRite : Bool) : Nat := if remarried && !newRite then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yehudah-b-zebida» then decide ((words.drop 9).take 5 = ["אמר", "רב", "יהודה", "בר", "זבידא"]) else
  if p = «aaron» then decide ((words.drop 42).take 2 = ["ואהרן", "ומרים"]) else
  if p = «miriam» then decide ((words.drop 43).take 2 = ["ומרים", "משוררים"]) else
  false

theorem textualCase (s m : Nat) :
    (inPassage «rebbi-yehudah-b-zebida» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 0).take 5 = ["לידתה", "במצרים", "והורתה", "שלא", "במצרים"]) ∧
    (s = 210 → m = 80 → ageAtMoses s m = 130) := by
  refine ⟨by decide, ?_⟩
  unfold ageAtMoses
  omega

theorem consequence  :
    (inPassage «rebbi-yehudah-b-zebida» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 40).take 2 = ["הושיבה", "באפריון"]) ∧
    (verbUsed true true = 0 ∧ verbUsed true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JochebedAtOneHundredThirty
