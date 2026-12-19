import VerifiedTalmud.Catalog
/-! 102a:17. Take either direction of the wheat and barley exchange. The two baraitot charge the loss to the agent alone. Record agent first and principal second. Use Rabbi Yoḥanan’s proposed alignment with Rabbi Meir and Rabbi Yehuda, before the following objection. Count in half-units so even division is exact. -/
namespace Talmud.TheAgentSwapsTheGrain
open Catalog

def words : List String := ["תנו", "רבנן", "הנותן", "מעות", "לשלוחו"]

def context102bp2 : List String := ["אמר", "רבי", "יוחנן", "לא", "קשיא", "הא", "ר\"מ", "והא", "רבי", "יהודה"]
def context102bp3 : List String := ["הא", "ר\"מ", "דאמר", "שינוי", "קונה", "והא", "רבי", "יהודה", "דאמר", "שינוי", "אינו", "קונה"]
def context102bp1 : List String := ["ליקח", "לו", "חטין", "ולקח", "מהם", "שעורין", "שעורין", "ולקח", "מהם", "חטין", "תניא", "חדא", "אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לו", "ותני", "חדא", "אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לאמצע"]
def portions (acquires : Bool) (halfGain : Nat) :=
  if acquires then (2 * halfGain, 0) else (halfGain, halfGain)
def charge (_ : Bool) (loss : Nat) := (loss, 0)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context102bp2.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((context102bp3.drop 1).take 4 = ["ר\"מ", "דאמר", "שינוי", "קונה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context102bp3.drop 6).take 6 = ["רבי", "יהודה", "דאמר", "שינוי", "אינו", "קונה"]) else
  false

theorem textualCase (d : Nat) :
    ((words.drop 2).take 3 = ["הנותן", "מעות", "לשלוחו"]) ∧
    (((context102bp1.drop 0).take 10 = ["ליקח", "לו", "חטין", "ולקח", "מהם", "שעורין", "שעורין", "ולקח", "מהם", "חטין"] ∧ (context102bp1.drop 12).take 8 = ["אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לו"] ∧ (context102bp1.drop 22).take 8 = ["אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לאמצע"]) ∧ (charge true d = charge false d ∧ (charge false d).1 = d ∧ (charge true d).2 = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [charge]

theorem consequence (g : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 3 = ["הנותן", "מעות", "לשלוחו"]) ∧
    (((context102bp1.drop 0).take 10 = ["ליקח", "לו", "חטין", "ולקח", "מהם", "שעורין", "שעורין", "ולקח", "מהם", "חטין"] ∧ (context102bp1.drop 12).take 8 = ["אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לו"] ∧ (context102bp1.drop 22).take 8 = ["אם", "פחתו", "פחתו", "לו", "ואם", "הותירו", "הותירו", "לאמצע"]) ∧ ((portions true g = portions false g ↔ g = 0) ∧ (portions false g).1 + (portions false g).2 = (portions true g).1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [portions]
  <;> omega

end Talmud.TheAgentSwapsTheGrain
