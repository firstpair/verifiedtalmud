import VerifiedTalmud.Catalog
/-! 40a:12–13. Code the two possible limits as true and false, once for the owner and once for the item. A true flag means he hung it himself and so has a sign in it. Ravina and Rav Kahana in this passage are not linked. -/
namespace Talmud.HungMeatAndTheOwnersFeet
open Catalog

def paragraph12 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ואי", "אינהו", "תלו", "ליה", "לא", "שקיל", "והאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הלכה", "כר'", "דוסא", "א\"ל", "רב", "אשי", "לרב", "כהנא", "ואי", "אינהו", "תלו", "ליה", "לא", "שקיל", "והתנן", "הבהמה", "והכלים", "כרגלי", "הבעלים"]
def paragraph13 : List String := ["אלא", "שאני", "רב", "חנא", "בר", "חנילאי", "דגברא", "רבה", "הוא", "וטריד", "בשמעתיה", "וה\"ק", "ליה", "אי", "את", "תלית", "אית", "לך", "סימנא", "בגוויה", "ולא", "מסחת", "דעתך", "מניה", "זיל", "שקול", "ואי", "אינהו", "תלו", "לך", "מסחת", "דעתך", "ולא", "תשקול:"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayTake (hungItHimself : Bool) := hungItHimself
abbrev sameLimit (ownerLimit itemLimit : Bool) := ownerLimit == itemLimit

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 11).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rabbi-dosa» then decide ((words.drop 19).take 1 = ["דוסא"]) else
  if p = «rabbi-chana-b-chanilai» then decide ((words.drop 39).take 3 = ["חנא", "בר", "חנילאי"]) else
  false

theorem textualCase (o i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     (words.drop 32).take 4 = ["הבהמה", "והכלים", "כרגלי", "הבעלים"]) ∧
    (sameLimit o i = true ↔ o = i) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     (words.drop 49).take 7 = ["אי", "את", "תלית", "אית", "לך", "סימנא", "בגוויה"]) ∧
    (mayTake h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HungMeatAndTheOwnersFeet
