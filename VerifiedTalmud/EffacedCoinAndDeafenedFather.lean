import VerifiedTalmud.Catalog
/-! 98a:5–7. The first flag marks a reduction in the coin’s size, the second an injury beneath the surface. Flattening with a hammer does neither, so Rabba exempts; filing reduces the size and incurs liability. The flags are as before. Deafening always leaves a drop of blood in the ear, a hidden wound, so it incurs liability. -/
namespace Talmud.EffacedCoinAndDeafenedFather
open Catalog

def paragraph5 : List String := ["ואמר", "רבה", "השף", "מטבע", "של", "חבירו", "פטור", "מאי", "טעמא", "דהא", "לא", "עבד", "ולא", "מידי", "וה\"מ", "דמחייה", "בקורנסא", "וטרשיה", "אבל", "שייפא", "בשופינא", "חסורי", "חסריה"]
def paragraph6 : List String := ["מתיב", "רבא", "הכהו", "על", "עינו", "וסמאה", "על", "אזנו", "וחרשו", "עבד", "יוצא", "בהן", "לחירות", "כנגד", "עינו", "ואינו", "רואה", "כנגד", "אזנו", "ואינו", "שומע", "אין", "עבד", "יוצא", "בהן", "לחירות"]
def paragraph7 : List String := ["רבה", "לטעמיה", "דאמר", "רבה", "חרשו", "לאביו", "נהרג", "שאי", "אפשר", "לחרישה", "בלא", "חבורה", "דטפתא", "דדמא", "נפלת", "ליה", "באוניה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liable (sizeReduced hiddenWound : Bool) : Bool := sizeReduced || hiddenWound

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["השף", "מטבע", "של", "חבירו", "פטור"]) ∧
    (liable s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 5 = ["שאי", "אפשר", "לחרישה", "בלא", "חבורה"]) ∧
    (liable s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EffacedCoinAndDeafenedFather
