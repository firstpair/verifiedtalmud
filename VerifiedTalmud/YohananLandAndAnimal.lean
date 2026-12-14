import VerifiedTalmud.Catalog
/-! 54b:3. Read the first object following the shared attribution and introductory wording. Check that digging occurs before the second transmission and exchange after it. -/
namespace Talmud.YohananLandAndAnimal
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "אע\"פ", "שאמרו", "המשתחוה", "לקרקע", "עולם", "לא", "אסרה", "חפר", "בה", "בורות", "שיחין", "ומערות", "אסרה", "כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "יוחנן", "אע\"פ", "שאמרו", "המשתחוה", "לבעלי", "חיים", "לא", "אסרן", "עשאן", "חליפין", "לעבודת", "כוכבים", "אסרן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def casesNamed := hits.map fun i => letters (words.getD (i+5) "")

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 22).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 0).take 6 = ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן"] ∧
     (words.drop 19).take 8 = ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "יוחנן"]) ∧
    (casesNamed = ["לקרקע","לבעלי"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 13).take 6 = ["חפר", "בה", "בורות", "שיחין", "ומערות", "אסרה"] ∧
     (words.drop 34).take 5 = ["עשאן", "חליפין", "לעבודת", "כוכבים", "אסרן"]) ∧
    (hits.headD 0 < 13 ∧ 13 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 34) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananLandAndAnimal
