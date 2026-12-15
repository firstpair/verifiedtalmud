import VerifiedTalmud.Catalog
/-! 12b:1–2. The first flag says the trunk is inside, the second that the boughs are inside. A cave follows its entrance, and a tree follows its boughs, wherever its trunk stands. The first flag says the trunk is inside, the second that the boughs are inside. For second tithe Rabbi Yehuda is stringent both ways: if either part is inside, the tithe may not be redeemed there, and if either part is outside, it may not be eaten there unredeemed. -/
namespace Talmud.TreeStraddlingTheCityBoundary
open Catalog

def paragraph1 : List String := ["ר'", "יהודה", "אומר", "במערה", "הולך", "אחר", "פתחה", "באילן", "הולך", "אחר", "נופו"]
def paragraph2 : List String := ["אימור", "דשמעת", "ליה", "לר\"י", "גבי", "מעשר", "לחומרא", "עיקרו", "בחוץ", "ונופו", "בפנים", "כי", "היכי", "דבנופו", "לא", "מצי", "פריק", "בעיקרו", "נמי", "לא", "מצי", "פריק", "עיקרו", "מבפנים", "ונופו", "מבחוץ", "כי", "היכי", "דבנופו", "לא", "מצי", "אכיל", "בלא", "פדייה", "בעיקרו", "נמי", "לא", "מצי", "אכיל", "בלא", "פדייה"]

def words : List String := paragraph1 ++ paragraph2
abbrev caveInside (entranceIn : Bool) : Bool := entranceIn
abbrev treeInside (trunkIn boughsIn : Bool) : Bool := boughsIn
abbrev mayRedeemThere (trunkIn boughsIn : Bool) : Bool := !trunkIn && !boughsIn
abbrev mayEatUnredeemed (trunkIn boughsIn : Bool) : Bool := trunkIn && boughsIn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (t b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 11 = ["ר'", "יהודה", "אומר", "במערה", "הולך", "אחר", "פתחה", "באילן", "הולך", "אחר", "נופו"]) ∧
    (treeInside t b = b ∧ caveInside b = b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 11 = ["כי", "היכי", "דבנופו", "לא", "מצי", "פריק", "בעיקרו", "נמי", "לא", "מצי", "פריק"]) ∧
    (mayRedeemThere t b = true ↔ t = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.TreeStraddlingTheCityBoundary
