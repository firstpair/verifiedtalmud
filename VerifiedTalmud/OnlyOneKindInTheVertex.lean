import VerifiedTalmud.Catalog
/-! 3:3:2. Count the kinds sown in the vertex. Any second kind is excluded. -/
namespace Talmud.OnlyOneKindInTheVertex
open Catalog

def words : List String := ["הלכה:", "הָיָה", "רֹאשׁ", "תּוֹר", "כו׳.", "תַּנֵּי", "בַּר", "קַפָּרָא", "אֵינוֹ", "זוֹרֵעַ", "לְתוֹכָהּ", "אֶלָּא", "מִין", "אֶחָד", "בִּלְבַד."]

abbrev permitted2190 (kinds : Nat) : Prop := kinds ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 6).take 2 = ["בַּר", "קַפָּרָא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 5).take 10 = ["תַּנֵּי", "בַּר", "קַפָּרָא", "אֵינוֹ", "זוֹרֵעַ", "לְתוֹכָהּ", "אֶלָּא", "מִין", "אֶחָד", "בִּלְבַד."]) ∧
    (permitted2190 k ↔ k ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold permitted2190
  omega

theorem consequence (k : Nat) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 11).take 4 = ["אֶלָּא", "מִין", "אֶחָד", "בִּלְבַד."]) ∧
    (1 < k → ¬ permitted2190 k) := by
  refine ⟨by decide, ?_⟩
  unfold permitted2190
  omega

end Talmud.OnlyOneKindInTheVertex
