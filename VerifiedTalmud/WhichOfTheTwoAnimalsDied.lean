import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:17. Use the testimony of Yehoshua and Tzadok for death of the designated lamb. For death of the donkey use the two views in the following clause. Hold the death of the firstborn donkey fixed. The two responses are Eliezer’s and that of the Sages. Exactly one of the two obligations is imposed in each. -/
namespace Talmud.WhichOfTheTwoAnimalsDied
open Catalog

def words : List String := ["העיד", "רבי", "יהושע", "ורבי", "צדוק", "על", "פדיון", "פטר", "חמור", "שמת", "שאין", "כאן", "לכהן", "כלום", "מת", "פטר", "חמור", "ר\"א", "אומר", "יקבר", "ומותר", "בהנאתו", "של", "טלה", "וחכ\"א", "א\"צ", "להקבר", "וטלה", "לכהן:"]


def due (donkey rabbis : Bool) := donkey && rabbis
def bury (donkey rabbis : Bool) := donkey && !rabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-tzadok-donkey» then decide ((words.drop 3).take 2 = ["ורבי", "צדוק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["ר\"א", "אומר"]) else
  false

theorem deathOfTheLamb (r : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-tzadok-donkey» = true ∧
     (words.drop 0).take 14 = ["העיד", "רבי", "יהושע", "ורבי", "צדוק", "על", "פדיון", "פטר", "חמור", "שמת", "שאין", "כאן", "לכהן", "כלום"]) ∧
    (due true r ≠ due false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem deathOfTheDonkey (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 15 = ["מת", "פטר", "חמור", "ר\"א", "אומר", "יקבר", "ומותר", "בהנאתו", "של", "טלה", "וחכ\"א", "א\"צ", "להקבר", "וטלה", "לכהן:"]) ∧
    ((bury true r || due true r) = true ∧ (bury true r && due true r) = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhichOfTheTwoAnimalsDied
