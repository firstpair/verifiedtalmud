import VerifiedTalmud.Catalog
/-! 37b:1. The flags mark a blade and a handle. Gold is too soft for a blade, so Abaye refers the golden knives to their handles. The baraita lists four parts, knife handles among them, so the Gemara explains Abaye as speaking of the handles of axes and hatchets. -/
namespace Talmud.GoldenKnifeHandles
open Catalog

def words : List String := ["אמר", "אביי", "בידות", "סכינין", "מיתיבי", "אף", "הוא", "עשה", "כני", "כלים", "ואוגני", "כלים", "וידות", "כלים", "וידות", "סכינין", "של", "יום", "הכפורים", "של", "זהב", "תרגומא", "אביי", "בקתתא", "דנרגי", "וחציני"]

abbrev madeOfGold (blade handle : Bool) := handle && !blade
abbrev listedParts : List String := ["bases", "stands", "handles of vessels", "handles of knives"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "בידות"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 2 = ["בידות", "סכינין"]) ∧
    (madeOfGold false true = true ∧ madeOfGold true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 8 = ["כני", "כלים", "ואוגני", "כלים", "וידות", "כלים", "וידות", "סכינין"]) ∧
    (listedParts.length = 4 ∧ listedParts.getLast? = some "handles of knives") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldenKnifeHandles
