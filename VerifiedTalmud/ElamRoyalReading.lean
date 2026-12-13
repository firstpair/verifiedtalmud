import VerifiedTalmud.Catalog
/-! 10b:29. The opening exposition assigns the singular royal figure to Vashti and the plural group to Haman together with ten sons. Counting the figures in this exposition gives twelve in all, with ten more in the second group. -/
namespace Talmud.ElamRoyalReading
open Catalog

def words : List String := ["רבה", "בר", "עופרן", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא", "(ירמיהו", "מט,", "לח)", "ושמתי", "כסאי", "בעילם", "והאבדתי", "משם", "מלך", "ושרים", "מלך", "זו", "ושתי", "ושרים", "זה", "המן", "ועשרת", "בניו"]

def royal (p : Person) := if p = «vashti» then 1 else if p = «haman» then 11 else 0

def inPassage (p : Person) : Bool :=
  if p = «vashti» then decide ((words.drop 21).take 1 = ["ושתי"]) else
  if p = «haman» then decide ((words.drop 24).take 1 = ["המן"]) else
  false

theorem textualCase  :
    (inPassage «vashti» = true ∧
     inPassage «haman» = true ∧
     (words.drop 19).take 8 = ["מלך", "זו", "ושתי", "ושרים", "זה", "המן", "ועשרת", "בניו"]) ∧
    (royal «vashti» = 1 ∧ royal «haman» = 1 + 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «vashti» = true ∧
     inPassage «haman» = true ∧
     (words.drop 15).take 4 = ["והאבדתי", "משם", "מלך", "ושרים"]) ∧
    (royal «vashti» + royal «haman» = 12 ∧ royal «haman» - royal «vashti» = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElamRoyalReading
