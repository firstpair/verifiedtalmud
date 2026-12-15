import VerifiedTalmud.Catalog
/-! 11a:20–21. Reish Lakish says the Holy Spirit announced it; the number measures affliction, and the more they afflicted the more Israel multiplied. The Egyptians then made Israel work; each further measure of affliction brought one more measure of growth. -/
namespace Talmud.MoreTheyAfflictedMoreTheyMultiplied
open Catalog

def paragraph20 : List String := ["(שמות", "א,", "יב)", "וכאשר", "יענו", "אותו", "כן", "ירבה", "וכן", "יפרוץ", "כן", "רבו", "וכן", "פרצו", "מיבעי", "ליה", "אמר", "ר\"ל", "רוח", "הקדש", "מבשרתן", "כן", "ירבה", "וכן", "יפרוץ", "(שמות", "א,", "יב)", "ויקוצו", "מפני", "בני", "ישראל", "מלמד", "שהיו", "דומין", "בעיניהם", "כקוצים"]
def paragraph21 : List String := ["(שמות", "א,", "יב)", "ויעבידו", "מצרים", "את", "בני", "ישראל"]

def words : List String := paragraph20 ++ paragraph21
abbrev multiplied (affliction : Nat) : Nat := affliction + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 10 = ["כן", "ירבה", "וכן", "יפרוץ", "כן", "רבו", "וכן", "פרצו", "מיבעי", "ליה"]) ∧
    (a ≤ b → multiplied a ≤ multiplied b ∧ multiplied a > a) := by
  refine ⟨by decide, ?_⟩
  unfold multiplied
  omega

theorem consequence (a : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 4 = ["ויעבידו", "מצרים", "את", "בני"]) ∧
    (multiplied (a + 1) = multiplied a + 1) := by
  refine ⟨by decide, ?_⟩
  unfold multiplied
  omega

end Talmud.MoreTheyAfflictedMoreTheyMultiplied
