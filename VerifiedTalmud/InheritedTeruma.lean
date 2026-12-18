import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InheritedTeruma
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<a ∧ 0<b ∧ c=a+b)

def attribution6 : List String := ["מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא", "קוֹנָם", "כֹּהֲנִים", "לְוִיִּם", "נֶהֱנִין", "לִי", "יִטְּלוֹ", "בְעַל", "כָּרְחוֹ.", "פָּתַר", "לָהּ", "בְּאוֹמֵר", "אֵי", "אֵיפְשִׁי", "לִיתֵּן", "מַתָּנָה", "כָּל", "עִיקָּר.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן", "דְּתַנֵּינָן", "כֹּהֲנִים", "אֵלּוּ", "לְוִיִים", "אֵלּוּ", "נֶהֱנִין", "לִי", "יִטְּלוּ", "אֲחֵרִים.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן", "אֹמֵר", "הוּא", "יִשְׂרָאֵל", "לְיִשְׂרָאֵל", "הֵילָךְ", "סֶלַע", "זֶה", "וְתֵן", "בְּכוֹר", "זֶה", "לְבֶן", "בִּתִּי", "כֹהֶן.", "פָּתַר", "לָהּ", "בְּרוֹצֶה", "לִיתְּנוֹ", "לִשְׁנַיִם", "כֹּהֲנִים", "וּבֶן", "בִּתּוֹ", "אֶחָד", "מֵהֶן", "וְהוּא", "אָמַר", "הֵילָךְ", "סֶלַע", "זוֹ", "וְתֵן", "כוּלָּן", "לְבֶן", "בִּתִּי", "כֹהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution6.drop 3).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא"]) else
  false

theorem transfer (a b c : Nat) (h : allocation «rabbi-yochanan-b-napacha» a b c) : (participant «rabbi-yose-b-chanina» = true) ∧
    (a<c ∧ c-a=b ∧ c≠a) := by
  refine ⟨by decide, ?_⟩
  unfold allocation at *
  grind

theorem constraint (a c : Nat) : (participant «rabbi-yose-b-chanina» = true) ∧
    ((∃ b, allocation «rabbi-yochanan-b-napacha» a b c) ↔ (0<a ∧ a<c)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation
  constructor
  · rintro ⟨b,h⟩
    omega
  · intro h
    exact ⟨c-a, rfl, by omega⟩

end Talmud.InheritedTeruma
