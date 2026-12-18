import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:13. The flags mark that the visitors came to comfort him and that they drank much and laughed. A proper visit to the afflicted comforts without carousing. He says that only getting up and dancing were missing: two acts. -/
namespace Talmud.VisitorsWhoDrankTooMuch
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "בְּרֵיהּ", "דְּרִבִּי", "[חִיָיא]", "כָּתוֹבָה", "מָטְתֵיהּ", "אוֹנֵס.", "וְעָלוּן", "לְגַבֵּיהּ", "רִבִּי", "מָנָא", "וְרִבִּי", "יוּדָן", "וַהֲוָּה", "חֲמָר", "טָב", "וְאִישְׁתּוּן", "סַגִּין", "וְגָחְכִין.", "לְמָחָר", "אָתוּן", "בַּעְיָין", "מֵיעוּל", "גַּבֵּיהּ.", "אָמַר", "לוֹן", "רַבָּנָן", "אָכֵן", "בַּר", "נָשׁ", "עֲבֵיד", "לְחַבְרֵיהּ.", "לָא", "הֲוִינָן", "חֲסֵרִין", "אֶתְמֹל", "אֶלָּא", "מֵיקוּם", "וּמִירְקוֹד."]

abbrev properVisit (comforts drinksMuch : Bool) : Bool := comforts && !drinksMuch
abbrev missingActs (rising dancing : Nat) : Nat := rising + dancing

def inPassage (p : Person) : Bool :=
  if p = «rebbi-isaac-b-rebbi-hiyya-the-scribe1» then decide ((words.drop 1).take 3 = ["יִצְחָק", "בְּרֵיהּ", "דְּרִבִּי"]) else
  if p = «rabbi-yudan» then decide ((words.drop 13).take 1 = ["יוּדָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «mana-berakhot-mourning» then decide ((words.drop 10).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (c d : Bool) :
    (participant «mana-berakhot-mourning» = true) ∧
    ((inPassage «rebbi-isaac-b-rebbi-hiyya-the-scribe1» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 28).take 4 = ["אָכֵן", "בַּר", "נָשׁ", "עֲבֵיד"]) ∧
    (properVisit c d = true ↔ c = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (r d : Nat) :
    (participant «mana-berakhot-mourning» = true) ∧
    ((inPassage «rebbi-isaac-b-rebbi-hiyya-the-scribe1» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 33).take 6 = ["לָא", "הֲוִינָן", "חֲסֵרִין", "אֶתְמֹל", "אֶלָּא", "מֵיקוּם"]) ∧
    (r = 1 → d = 1 → missingActs r d = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold missingActs
  omega

end Talmud.VisitorsWhoDrankTooMuch
