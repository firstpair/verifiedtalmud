import VerifiedTalmud.Catalog
/-! 17a:10–13. Rank stringency by number. If the lighter tithe already reaches the threshold for lashes, the stricter first fruits do as well. The flags mark eating outside the wall and eating before the blood is sprinkled. The first is already known a fortiori. -/
namespace Talmud.ShimonLashesDerivation
open Catalog

def paragraph10 : List String := ["ולימא", "זו", "דברי", "רבי", "שמעון", "סתימתאה", "הא", "קא", "משמע", "לן", "דרבי", "עקיבא", "כרבי", "שמעון", "סבירא", "ליה"]
def paragraph11 : List String := ["מאי", "ר'", "שמעון", "דתניא", "(דברים", "יב,", "יז)", "ותרומת", "ידך", "אלו", "בכורים"]
def paragraph12 : List String := ["אמר", "רבי", "שמעון", "מה", "בא", "זה", "ללמדנו", "אם", "לאוכלן", "חוץ", "לחומה", "קל", "וחומר", "ממעשר", "הקל", "ומה", "מעשר", "הקל", "אוכלן", "חוץ", "לחומה", "לוקה", "בכורים", "לא", "כל", "שכן", "הא", "לא", "בא", "הכתוב", "אלא", "לאוכל", "מבכורים", "עד", "שלא", "קרא", "עליהן", "שהוא", "לוקה"]
def paragraph13 : List String := ["(דברים", "יב,", "יז)", "ונדבותיך", "זו", "תודה", "ושלמים", "אמר", "רבי", "שמעון", "מה", "בא", "זה", "ללמדנו", "אם", "לאוכלן", "חוץ", "לחומה", "קל", "וחומר", "ממעשר", "הא", "לא", "בא", "הכתוב", "אלא", "לאוכל", "בתודה", "ובשלמים", "לפני", "זריקה", "שהוא", "לוקה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev newLaw (outsideWall beforeSprinkling : Bool) := !outsideWall && beforeSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["עקיבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (t m b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 4 = ["קל", "וחומר", "ממעשר", "הקל"]) ∧
    (t ≤ m → m ≤ b → t ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 92).take 7 = ["לאוכל", "בתודה", "ובשלמים", "לפני", "זריקה", "שהוא", "לוקה"]) ∧
    (newLaw o b = true ↔ o = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.ShimonLashesDerivation
