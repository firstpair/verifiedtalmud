import VerifiedTalmud.Catalog
/-! 1:2:7. Place the boundaries and the person on one line in whole units. Standing strictly between them needs a gap of more than one unit. Rabbi Bun bar Ḥiyya’s case keeps the doubt alive because the person belongs to neither side. -/
namespace Talmud.BetweenTwoBoundaries
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "עֲקִיבָה", "אַדַּיִין", "הוּא", "סָפֵק.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "בָּעוֹמֵד", "בֵּין", "שְׁנֵי", "תְחוּמִין.", "בֵּין", "שְׁנֵי", "תְחוּמֵי", "אֶרֶץ", "יִשְׂרָאֵל", "לִתְחוּמֵי", "אֶרֶץ", "יִשְׂרָאֵל."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["עֲקִיבָה"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 9).take 3 = ["בּוּן", "בַּר", "חִיָיה."]) else
  false

theorem textualCase (a x b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 12).take 4 = ["בָּעוֹמֵד", "בֵּין", "שְׁנֵי", "תְחוּמִין."]) ∧
    (a < x → x < b → a + 1 < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a x b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 4).take 3 = ["אַדַּיִין", "הוּא", "סָפֵק."]) ∧
    (a < x → x < b → x ≠ a ∧ x ≠ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetweenTwoBoundaries
