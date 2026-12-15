import VerifiedTalmud.Catalog
/-! 44b:12–13. The flags mark that the slave followed his master to Syria and that the master sold him there. Then the slave goes free; Rabbi Ḥiyya taught instead that he lost his right. The flags mark that the slave was sold in Syria and that his master intended to return to Eretz Yisrael. He goes free when both hold; without the intent he has lost his right. -/
namespace Talmud.SlaveWhoFollowedHisMasterToSyria
open Catalog

def paragraph12 : List String := ["אמר", "ר'", "אבהו", "שנה", "לי", "רבי", "יוחנן", "עבד", "שיצא", "אחר", "רבו", "לסוריא", "ומכרו", "שם", "רבו", "יצא", "לחירות", "והתני", "ר'", "חייא", "איבד", "את", "זכותו"]
def paragraph13 : List String := ["לא", "קשיא", "כאן", "שדעת", "רבו", "לחזור", "כאן", "שאין", "דעת", "רבו", "לחזור"]

def words : List String := paragraph12 ++ paragraph13
abbrev yochananFreed (followedMaster soldThere : Bool) : Bool := followedMaster && soldThere
abbrev freedByIntent (soldThere masterMeansReturn : Bool) : Bool := soldThere && masterMeansReturn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 1 = ["חייא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 10 = ["עבד", "שיצא", "אחר", "רבו", "לסוריא", "ומכרו", "שם", "רבו", "יצא", "לחירות"]) ∧
    (yochananFreed f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 25).take 9 = ["כאן", "שדעת", "רבו", "לחזור", "כאן", "שאין", "דעת", "רבו", "לחזור"]) ∧
    (freedByIntent s r = true ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.SlaveWhoFollowedHisMasterToSyria
