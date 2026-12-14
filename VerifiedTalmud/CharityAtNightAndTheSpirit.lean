import VerifiedTalmud.Catalog
/-! 5:4:3. The chief of the spirits charges Rabbi Ḥinena bar Pappa with entering the night, his domain. The first flag marks that charge. He answers with the verse on a gift in secret, and the spirit flees. -/
namespace Talmud.CharityAtNightAndTheSpirit
open Catalog

def words : List String := ["רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "הֲוָה", "מַפְלִיג", "מִצְוָה", "בַלַּיְלִיָא.", "חַד", "זְמַן", "פְּגַע", "בֵּיהּ", "רַבְּהוֹן", "דְּרוּחַיָיא.", "אֲמַר", "לֵיהּ.", "לֹא", "כֵן", "אַלְפָּן", "רִבִּי.", "לֹא", "תַּשִּׂיג", "גְּבוּל", "רֵעֲךָ.", "אֲמַר", "לֵיהּ.", "וְלֹא", "כֵן", "כְּתִיב", "מַתָּן", "בַּסֵּתֶר", "יִכְפֶּה", "אָף.", "וַהֲוָה", "מִיסְתָּפֵי", "מִינֵּיהּ", "וַעֲרַק", "מִן", "קוֹמוֹי."]

abbrev prevails (boundaryClaim secretGiftVerse : Bool) := secretGiftVerse

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((words.drop 1).take 3 = ["חִינְנָא", "בַּר", "פַּפָּא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 20).take 3 = ["לֹא", "תַּשִּׂיג", "גְּבוּל"]) ∧
    (prevails true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 29).take 3 = ["מַתָּן", "בַּסֵּתֶר", "יִכְפֶּה"]) ∧
    (prevails b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CharityAtNightAndTheSpirit
