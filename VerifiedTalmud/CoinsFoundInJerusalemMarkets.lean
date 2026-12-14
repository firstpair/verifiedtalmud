import VerifiedTalmud.Catalog
/-! 7a:9–10. The first flag says the coins were found during a pilgrimage festival, the second that the markets are swept daily. Found during the festival they are second tithe; at other times they are ordinary money. Because the markets are swept every day, the earlier coins are gone and these are new ones. Without daily sweeping, coins found the day after would still be presumed tithe. -/
namespace Talmud.CoinsFoundInJerusalemMarkets
open Catalog

def paragraph9 : List String := ["בירושלים", "בשעת", "הרגל", "מעשר", "בשאר", "ימות", "השנה", "חולין"]
def paragraph10 : List String := ["ואמר", "רב", "שמעיה", "בר", "זירא", "מאי", "טעמא", "הואיל", "ושוקי", "ירושלים", "עשויין", "להתכבד", "בכל", "יום", "אלמא", "אמרי'", "קמאי", "קמאי", "אזלי", "ליה", "והני", "אחריני", "נינהו", "הכא", "נמי", "נימא", "קמא", "קמא", "אזיל", "והאי", "דהאידנא", "הוא"]

def words : List String := paragraph9 ++ paragraph10
abbrev presumedTithe (duringFestival marketsSwept : Bool) : Bool := duringFestival || !marketsSwept

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya-b-zeeira» then decide ((words.drop 8).take 5 = ["ואמר", "רב", "שמעיה", "בר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     (words.drop 0).take 8 = ["בירושלים", "בשעת", "הרגל", "מעשר", "בשאר", "ימות", "השנה", "חולין"]) ∧
    (presumedTithe true true = true ∧ presumedTithe false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     (words.drop 15).take 7 = ["הואיל", "ושוקי", "ירושלים", "עשויין", "להתכבד", "בכל", "יום"]) ∧
    (presumedTithe false false = true ∧ presumedTithe f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CoinsFoundInJerusalemMarkets
