import VerifiedTalmud.Catalog
/-! 56a:24. Preserve the euphemism concerning the Name and the abbreviation for idolatry as separate items. Group bloodshed and the limb from a living animal as multiword entries. -/
namespace Talmud.CountingTheNoahideList
open Catalog

def words : List String := ["תנו", "רבנן", "שבע", "מצות", "נצטוו", "בני", "נח", "דינין", "וברכת", "השם", "ע\"ז", "גילוי", "עריות", "ושפיכות", "דמים", "וגזל", "ואבר", "מן", "החי"]

abbrev items := words.drop 7
abbrev units := [items.take 1, (items.drop 1).take 2, (items.drop 3).take 1, (items.drop 4).take 2, (items.drop 6).take 2, (items.drop 8).take 1, items.drop 9]

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 6).take 1 = ["נח"]) else
  false

theorem textualCase  :
    (inPassage «noah» = true ∧
     (words.drop 2).take 5 = ["שבע", "מצות", "נצטוו", "בני", "נח"] ∧
     (words.drop 7).take 6 = ["דינין", "וברכת", "השם", "ע\"ז", "גילוי", "עריות"]) ∧
    (units.take 4 = [["דינין"],["וברכת","השם"],["ע\"ז"],["גילוי","עריות"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «noah» = true ∧
     (words.drop 13).take 6 = ["ושפיכות", "דמים", "וגזל", "ואבר", "מן", "החי"]) ∧
    (units.drop 4 = [["ושפיכות","דמים"],["וגזל"],["ואבר","מן","החי"]] ∧ units.length = 7 ∧ units.flatten = items) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingTheNoahideList
