import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:13. Yoḥanan dates the episode to the son’s time. Compare the two questioners, the son who receives their delegation and his father. The son has a role entry even though no given name is supplied here. Restrict the roles to the original questioners and the recipient. Neither delegation has an individual name here. -/
namespace Talmud.TheSonOfHaninaBenAntigonos
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "בימי", "בנו", "של", "רבי", "חנינא", "בן", "אנטיגנוס", "נשנית", "משנה", "זו", "רבי", "יהודה", "ור'", "יוסי", "איסתפק", "להו", "מילתא", "בטהרות", "שדרו", "רבנן", "לגבי", "בנו", "של", "ר'", "חנינא", "בן", "אנטיגנוס", "אזילו", "אמרו", "ליה", "לעיין", "בה", "אשכחוה", "דקא", "טעין", "טהרות", "אותיב", "רבנן", "מדידיה", "לגבייהו", "וקאי", "איהו", "לעיוני", "בה"]


def questioners := [«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]
def destination := «son-of-hanina-ben-antigonos»
def readilyIdentified (p : Person) := p ∈ questioners ∨ p = destination

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «son-of-hanina-ben-antigonos» then decide ((words.drop 24).take 6 = ["בנו", "של", "ר'", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 6).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["יוסי", "איסתפק"]) else
  false

theorem twoDifferentGenerations :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «son-of-hanina-ben-antigonos» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 10 = ["בימי", "בנו", "של", "רבי", "חנינא", "בן", "אנטיגנוס", "נשנית", "משנה", "זו"] ∧
     (words.drop 13).take 8 = ["רבי", "יהודה", "ור'", "יוסי", "איסתפק", "להו", "מילתא", "בטהרות"] ∧
     (words.drop 21).take 9 = ["שדרו", "רבנן", "לגבי", "בנו", "של", "ר'", "חנינא", "בן", "אנטיגנוס"]) ∧
    ((questioners ++ [destination,«rabbi-hanina-b-antigonos»]).Nodup ∧ destination ≠ «rabbi-hanina-b-antigonos» ∧ destination = «son-of-hanina-ben-antigonos») := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeRoles (p : Person) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «son-of-hanina-ben-antigonos» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 21).take 9 = ["שדרו", "רבנן", "לגבי", "בנו", "של", "ר'", "חנינא", "בן", "אנטיגנוס"] ∧
     (words.drop 39).take 8 = ["אותיב", "רבנן", "מדידיה", "לגבייהו", "וקאי", "איהו", "לעיוני", "בה"]) ∧
    (readilyIdentified p ↔ p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-yose-b-chalafta» ∨ p = «son-of-hanina-ben-antigonos») := by
  refine ⟨by decide, ?_⟩
  simp [readilyIdentified,questioners,destination,or_assoc]

end Talmud.TheSonOfHaninaBenAntigonos
