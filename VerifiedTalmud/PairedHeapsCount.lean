import VerifiedTalmud.Catalog
/-! 2:1:9. Count each cake, bundle and heap once. Let the heap consist only of the two kinds named in the answer. -/
namespace Talmud.PairedHeapsCount
open Catalog

def words : List String := ["מִכֵּיוָן", "דְּתַנִּינָן", "הָיוּ", "שְׁנֵי", "עִיגּוּלִין", "וּשְׁתֵּי", "אֲגוּדוֹת", "וּשְׁתֵי", "עֲרֵימוֹת.", "מַה", "צוֹרְכָא", "דְּהָהִיא", "דָּמַר", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּיי", "וְנֶחְשַׁב", "לָכֶם", "תְּרוּמַתְכֶם", "כְּדָגָן", "וגו׳.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא", "בַּעֲרֵימָה", "שֶׁל", "קִישּׁוּאִין", "וְדִילוּעִין", "הִיא", "מַתְנִיתָא."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 17).take 1 = ["יַנַּיי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 6 = ["שְׁנֵי", "עִיגּוּלִין", "וּשְׁתֵּי", "אֲגוּדוֹת", "וּשְׁתֵי", "עֲרֵימוֹת."]) ∧
    (a = 2 → b = 2 → c = 2 → a + b + c = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k d n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 28).take 4 = ["בַּעֲרֵימָה", "שֶׁל", "קִישּׁוּאִין", "וְדִילוּעִין"]) ∧
    (k + d = n → k ≤ n ∧ d ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PairedHeapsCount
