import VerifiedTalmud.Catalog
/-! 26a:7–10. First flag: they were found before the animal merchants; second: it is the Festival. Elsewhere in Jerusalem during the rest of the year they are non-sacred. The number counts the guests who might have lost the item; the flag marks a place swept every day, where whatever is found belongs to the last ones there (Rav Shemaya bar Ze’eira’s reason for the markets). In an inn for three Jews the owner cannot tell who lost it and despairs, as Reish Lakish says in the name of bar Kappara. -/
namespace Talmud.CoinsInTheSweptMarkets
open Catalog

def paragraph7 : List String := ["מי", "לא", "תנן", "מעות", "שנמצאו", "לפני", "סוחרי", "בהמה", "לעולם", "מעשר", "בהר", "הבית", "חולין"]
def paragraph8 : List String := ["ובירושלים", "בשאר", "ימות", "השנה", "חולין", "בשעת", "הרגל", "הכל", "מעשר"]
def paragraph9 : List String := ["ואמר", "ר'", "שמעיה", "בר", "זעירא", "מאי", "טעמא", "הואיל", "ושוקי", "ירושלים", "עשוין", "להתכבד", "בכל", "יום", "אלמא", "אמרינן", "קמאי", "קמאי", "אזלו", "והני", "אחריני", "נינהו", "הכא", "נמי", "קמא", "קמא", "אזל", "והני", "דבתרא", "הוא"]
def paragraph10 : List String := ["אמר", "ריש", "לקיש", "משום", "בר", "קפרא", "כגון", "שעשאו", "פונדק", "לשלשה", "ישראל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev isTithe (beforeMerchants festival : Bool) : Bool := beforeMerchants || festival
abbrev ownerKnown (guests : Nat) (sweptDaily : Bool) : Bool := sweptDaily || decide (guests ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya-b-zeeira» then decide ((words.drop 24).take 1 = ["שמעיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 54).take 1 = ["לקיש"]) else
  if p = «bar-kappara» then decide ((words.drop 57).take 1 = ["קפרא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 18).take 4 = ["בשעת", "הרגל", "הכל", "מעשר"]) ∧
    (isTithe false true = true ∧ isTithe false false = false ∧ isTithe true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 58).take 5 = ["כגון", "שעשאו", "פונדק", "לשלשה", "ישראל"]) ∧
    (ownerKnown 3 false = false ∧ ownerKnown 3 true = true ∧ ownerKnown 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinsInTheSweptMarkets
