import VerifiedTalmud.Catalog
/-! 8:8:8. The first flag is the charge that he trespasses on another’s domain. The second flag is the verse on a gift given in secret. -/
namespace Talmud.CharityByNight
open Catalog

def words : List String := ["רִבִּי", "חִינְנָא", "בַּר", "פַּפַּא", "הֲוָה", "מַפְלִיג", "מִינֵיהּ", "בַּלַּיְלִיָּא.", "חַד", "זְמָן", "פְּגַע", "בֵּיהּ", "רַבְּהוֹן", "דְּרוּחָיָא.", "אָמַר", "לֵיהּ", "לָא", "כָּךְ", "אוּלְפָּן", "רִבִּי", "אַל", "תַּסִּג", "גְּבוּל", "רֵעֲךָ.", "אָמַר", "לֵיהּ", "וְלֹא", "כֵן", "כְּתִיב", "מַתָּן", "בְּסֵתֶר", "יִכְפֶּה", "אָף", "וַהֲוָה", "[מִסְתַּפֵּיהּ]", "מִינֵיהּ", "וַעֲרַק", "מִן", "קוֹמוֹי."]

abbrev keepsGiving (boundaryCharge secretGiftVerse : Bool) := !boundaryCharge || secretGiftVerse

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִינְנָא", "בַּר", "פַּפַּא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 20).take 4 = ["אַל", "תַּסִּג", "גְּבוּל", "רֵעֲךָ."]) ∧
    (keepsGiving true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 29).take 4 = ["מַתָּן", "בְּסֵתֶר", "יִכְפֶּה", "אָף"]) ∧
    (keepsGiving c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CharityByNight
