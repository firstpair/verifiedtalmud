import VerifiedTalmud.Catalog
/-! 6:1:10. Count the onion and the leek. A true flag marks carrion nullified in the mixture. -/
namespace Talmud.ForbiddenTasteGauged
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וּלְאִיסּוּר", "מְשַׁעֲרִין", "אוֹתוֹ", "כְּאִילּוּ", "בַּבָּצָל", "כְּאִילּוּ", "בַּקֵפַלּוֹט.", "וְאַתְיָיא", "כַּיי", "דָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "נְבֵילָה", "שֶׁבִּיטְּלָהּ", "בִּשְׁחוּטָה", "בָּטֵל", "מַגָּעָהּ", "דְּבַר", "תּוֹרָה."]

abbrev contactImpure (nullified : Bool) := !nullified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 19).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 8).take 4 = ["כְּאִילּוּ", "בַּבָּצָל", "כְּאִילּוּ", "בַּקֵפַלּוֹט."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 22).take 7 = ["נְבֵילָה", "שֶׁבִּיטְּלָהּ", "בִּשְׁחוּטָה", "בָּטֵל", "מַגָּעָהּ", "דְּבַר", "תּוֹרָה."]) ∧
    (contactImpure n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ForbiddenTasteGauged
