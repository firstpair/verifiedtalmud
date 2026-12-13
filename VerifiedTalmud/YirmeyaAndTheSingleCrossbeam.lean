import VerifiedTalmud.Catalog
/-! 1:1:16. Rabbi Yirmeya reports opposite answers from Rabbi Zeira and Rabbi Abbahu without assigning either answer to a particular speaker. For integral gaps the two stated strict inequalities settle every value except three handbreadths. Both a strict cutoff and an inclusive cutoff satisfy the two reported cases. Their disagreement demonstrates why this wording alone cannot settle the boundary. -/
namespace Talmud.YirmeyaAndTheSingleCrossbeam
open Catalog

def words : List String := ["קוֹרָה", "אַחַת", "מָהוּ", "שֶׁתַּתִּיר", "שְׁנֵי", "מָבוֹאוֹת.", "רִבִּי", "יִרְמְיָה", "אָמַר.", "רִבִּי", "זֵירָא", "וְרִבִּי", "אַבָּהוּ.", "חַד", "אָמַר.", "אָסוּר.", "וְחַד", "אָמַר.", "מוּתָּר.", "מָאן", "דָּמַר.", "אָסוּר.", "בְּנוֹתְנִין", "לְמַעֲלָה", "מִשְּׁלֹשָׁה", "לְכוֹתְלֵי", "הַמָּבוֹי.", "מָאן", "דָּמַר.", "מוּתָּר.", "בְּנוֹתְנִין", "לְמַטָּה", "מִשְּׁלֹשָׁה", "בְּכוֹתְלֵי", "הַמָּבוֹי."]

def agrees (rule : Nat → Bool) :=
  (∀ h, h < 3 → rule h = true) ∧ (∀ h, 3 < h → rule h = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["רִבִּי", "זֵירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 11).take 2 = ["וְרִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (f g : Nat → Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 6 = ["קוֹרָה", "אַחַת", "מָהוּ", "שֶׁתַּתִּיר", "שְׁנֵי", "מָבוֹאוֹת."] ∧
     (words.drop 23).take 4 = ["לְמַעֲלָה", "מִשְּׁלֹשָׁה", "לְכוֹתְלֵי", "הַמָּבוֹי."] ∧
     (words.drop 31).take 4 = ["לְמַטָּה", "מִשְּׁלֹשָׁה", "בְּכוֹתְלֵי", "הַמָּבוֹי."]) ∧
    (agrees f → agrees g → (f = g ↔ f 3 = g 3)) := by
  refine ⟨by decide, ?_⟩
  intro hf hg
  constructor
  · intro h; rw [h]
  · intro h; funext n
    by_cases a : n < 3
    · exact (hf.1 n a).trans (hg.1 n a).symm
    by_cases b : 3 < n
    · exact (hf.2 n b).trans (hg.2 n b).symm
    have : n = 3 := by omega
    subst n; exact h

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 6 = ["חַד", "אָמַר.", "אָסוּר.", "וְחַד", "אָמַר.", "מוּתָּר."]) ∧
    (∃ f g, agrees f ∧ agrees g ∧ f 3 ≠ g 3) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun n => decide (n < 3),fun n => decide (n ≤ 3),?_,?_,by decide⟩ <;> constructor <;> intro h a <;> simp <;> omega

end Talmud.YirmeyaAndTheSingleCrossbeam
