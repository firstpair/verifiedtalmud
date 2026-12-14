import VerifiedTalmud.Catalog
/-! 1:5:4. Rebbi Joḥanan names two: prostration on fast days and the willow of the seventh day of Sukkot. Rebbi Ḥiyya bar Abba is written חייה בר ווא in this text and is the Amora rabbi-chiyya-b-abba. The rabbis of Caesarea add a third custom (מקזתה) to Rebbi Joḥanan’s two; c counts their additions. -/
namespace Talmud.TwoCustomsFromBabylonia
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר", "לְרִבִּי", "חִיָיה", "בַּר", "וָוא", "בַּבְלַיָיא", "תְּרֵין", "מִילִּין", "סַלְקוֹן", "בְּיֶדְכּוֹן", "מַפְשׁוּטִיתָא", "דְּתַעֲנִיתָא", "וַעֲרָבְתָא", "דְיוֹמָא", "שְׁבִיעִיָיא.", "וְרַבָּנִין", "דְּקֵיסָרִין", "אָמְרִין", "אַף", "הָדָא", "מַקְזְתָה."]

abbrev babylonianCustoms (caesareaAdditions : Nat) : Nat := 2 + caesareaAdditions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 4 = ["לְרִבִּי", "חִיָיה", "בַּר", "וָוא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 8).take 4 = ["תְּרֵין", "מִילִּין", "סַלְקוֹן", "בְּיֶדְכּוֹן"]) ∧
    (babylonianCustoms 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 17).take 5 = ["וְרַבָּנִין", "דְּקֵיסָרִין", "אָמְרִין", "אַף", "הָדָא"]) ∧
    (c = 1 → babylonianCustoms c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold babylonianCustoms
  omega

end Talmud.TwoCustomsFromBabylonia
