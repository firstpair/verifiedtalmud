import VerifiedTalmud.Catalog
/-! 10b:16. The flags mark that Absalom took the pillar and that he took it for himself. Reish Lakish reads it as a bad bargain he made for himself. The flags mark that the word is valley (deep) and that the king is the King of the world. He reads it as the deep counsel of the King of the world. -/
namespace Talmud.AbsalomsPillarInTheKingsValley
open Catalog

def words : List String := ["(שמואל", "ב", "יח,", "יח)", "ואבשלום", "לקח", "ויצב", "לו", "בחייו", "מאי", "לקח", "אמר", "ריש", "לקיש", "שלקח", "מקח", "רע", "לעצמו", "את", "מצבת", "אשר", "בעמק", "המלך", "וגו'", "א\"ר", "חנינא", "בר", "פפא", "בעצה", "עמוקה", "של", "מלכו", "של", "עולם"]

abbrev badBargain (tookPillar forHimself : Bool) : Bool := tookPillar && forHimself
abbrev deepCounsel (valley ofTheKing : Bool) : Bool := valley && ofTheKing

def inPassage (p : Person) : Bool :=
  if p = «absalom» then decide ((words.drop 4).take 1 = ["ואבשלום"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 25).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «absalom» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 14).take 4 = ["שלקח", "מקח", "רע", "לעצמו"]) ∧
    (badBargain t f = true → t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (v k : Bool) :
    (inPassage «absalom» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 28).take 6 = ["בעצה", "עמוקה", "של", "מלכו", "של", "עולם"]) ∧
    (deepCounsel v k = true ↔ v = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases k <;> decide

end Talmud.AbsalomsPillarInTheKingsValley
