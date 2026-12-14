import VerifiedTalmud.Catalog
/-! 64a:20–21. The verse lists five ornaments; Rabbi Elazar explains the last two, agil and kumaz, so the number of the others is three. The flags say the item is the kumaz, that the Targum is relied on, and that the acronym is read. Rabba draws the meaning from the verse itself, so the acronym suffices without the Targum. -/
namespace Talmud.AgilAndKumaz
open Catalog

def paragraph20 : List String := ["(במדבר", "לא,", "נ)", "ונקרב", "את", "קרבן", "ה'", "איש", "אשר", "מצא", "כלי", "זהב", "אצעדה", "וצמיד", "טבעת", "עגיל", "וכומז", "א\"ר", "אלעזר", "עגיל", "זה", "דפוס", "של", "דדין", "כומז", "זה", "דפוס", "של", "בית", "הרחם"]
def paragraph21 : List String := ["אמר", "רב", "יוסף", "אי", "הכי", "היינו", "דמתרגמינן", "מחוך", "דבר", "המביא", "לידי", "גיחוך", "אמר", "ליה", "רבה", "מגופיה", "דקרא", "ש\"מ", "כומז", "כאן", "מקום", "זימה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev listedOrnaments : Nat := 5
abbrev lewdItem (isKumaz byTargum byAcronym : Bool) : Bool := isKumaz && (byTargum || byAcronym)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 3 = ["א\"ר", "אלעזר", "עגיל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 42).take 3 = ["אמר", "ליה", "רבה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 5 = ["אצעדה", "וצמיד", "טבעת", "עגיל", "וכומז"]) ∧
    (k + 2 = listedOrnaments → k = 3) := by
  refine ⟨by decide, ?_⟩
  unfold listedOrnaments
  omega

theorem consequence (t a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 45).take 7 = ["מגופיה", "דקרא", "ש\"מ", "כומז", "כאן", "מקום", "זימה:"]) ∧
    (lewdItem true t true = true ∧ lewdItem false t a = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.AgilAndKumaz
