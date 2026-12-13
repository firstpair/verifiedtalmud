import VerifiedTalmud.Catalog
/-! 11:4:4. The famine and abundance distinction can separate a measured rule from an unrestricted one. Both tests still agree up to the stated limit. No assignment of the two years is required. If a quantity beyond the limit is refused, only the limited setting fits. Acceptance within the limit cannot identify a setting. -/
namespace Talmud.YirmeyaAndTheTwoHarvestConditions
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כֵּן", "הִיא", "שִׁיעוּרָהּ.", "וְהָתַנֵּי", "מְסַלֵּת", "בְּחִיטִּין", "כָּל", "שֶׁהוּא", "רוֹצֶה.", "וּמְנַקֵּב", "בְּיָרָק", "כָּל", "שֶׁהוּא", "רוֹצֶה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בְּמַעֲמִידוֹ", "עַל", "תְּרוּמָתוֹ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אִילָא", "כָּאן", "בִּשְׁנֵי", "רְעָבוֹן", "כָּאן", "בִּשְׁנֵי", "שׂוֹבַע."]

def permits (limited : Bool) (limit amount : Nat) := limited = false ∨ amount ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 27).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 30).take 2 = ["רִבִּי", "אִילָא"]) else
  false

theorem textualCase (l a : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 5).take 3 = ["כֵּן", "הִיא", "שִׁיעוּרָהּ."] ∧
     (words.drop 9).take 5 = ["מְסַלֵּת", "בְּחִיטִּין", "כָּל", "שֶׁהוּא", "רוֹצֶה."] ∧
     (words.drop 32).take 6 = ["כָּאן", "בִּשְׁנֵי", "רְעָבוֹן", "כָּאן", "בִּשְׁנֵי", "שׂוֹבַע."]) ∧
    ((permits true l a ↔ permits false l a) ↔ a ≤ l) := by
  refine ⟨by decide, ?_⟩
  simp [permits]

theorem consequence (b : Bool) (l n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 14).take 5 = ["וּמְנַקֵּב", "בְּיָרָק", "כָּל", "שֶׁהוּא", "רוֹצֶה."] ∧
     (words.drop 32).take 6 = ["כָּאן", "בִּשְׁנֵי", "רְעָבוֹן", "כָּאן", "בִּשְׁנֵי", "שׂוֹבַע."]) ∧
    (l < n → (¬ permits b l n ↔ b = true) ∧ permits b l l) := by
  refine ⟨by decide, ?_⟩
  intro h
  cases b <;> simp [permits] <;> omega

end Talmud.YirmeyaAndTheTwoHarvestConditions
