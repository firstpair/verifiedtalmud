import VerifiedTalmud.Catalog
/-! 54a:5–6. The number counts the days since washing and the flag marks a covered ewe. Covered ewes keep their wool clean as on its first day. The first flag marks the ruling following Rabbi Yehuda (Rav), the second binding to dry the udder. Rabbi Yehuda permits that case; Rabbi Yosei, followed by Shmuel, forbids all binding. -/
namespace Talmud.BoundUdderRavAndShmuel
open Catalog

def paragraph5 : List String := ["כבונות:", "מאי", "כבונות", "שמכבנין", "אותו", "למילת", "כדתנן", "שאת", "כצמר", "לבן", "מאי", "צמר", "לבן", "אמר", "רב", "ביבי", "בר", "אביי", "כצמר", "נקי", "בן", "יומו", "שמכבנין", "אותו", "למילת:"]
def paragraph6 : List String := ["והעזים", "יוצאות", "צרורות:", "איתמר", "רב", "אמר", "הלכה", "כר'", "יהודה", "ושמואל", "אמר", "הלכה", "כר'", "יוסי"]

def words : List String := paragraph5 ++ paragraph6
abbrev cleanWool (ageDays : Nat) (covered : Bool) : Bool := covered && ageDays ≤ 1
abbrev bindingPermitted (yehudaRuling forDrying : Bool) := yehudaRuling && forDrying

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 14).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rav» then decide ((words.drop 29).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 2 = ["כר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 4 = ["כצמר", "נקי", "בן", "יומו"]) ∧
    (cleanWool 1 true = true ∧ cleanWool 1 false = false ∧ cleanWool 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 10 = ["רב", "אמר", "הלכה", "כר'", "יהודה", "ושמואל", "אמר", "הלכה", "כר'", "יוסי"]) ∧
    (bindingPermitted true true = true ∧ bindingPermitted false d = false ∧ bindingPermitted true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BoundUdderRavAndShmuel
