import VerifiedTalmud.Catalog
/-! 4:4:3. They are pure in the tent of a corpse and impure when carried by a zav. The flags mark the tent and carrying; only carrying makes them impure. He holds them pure even when carried by a zav, because their manufacture is not finished. He is left unnamed: the catalog has two identical entries for Rabbi Elazar ben Tzadok that cannot yet be told apart. -/
namespace Talmud.UnfinishedRuralPans
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "עַל", "לָפַּסִּים", "אִרוֹנִיּוֹת", "שֶׁהֵן", "טְהוֹרוֹת", "בְּאֹהֶל", "הַמֵּת", "וּטְמֵאוֹת", "בְּמַשָּׂא", "הַזָּב.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "צָדוֹק", "אוֹמֵר.", "אַף", "בְּמַשָּׂא", "הַזָּב", "טְהוֹרוֹת.", "מִפְּנֵי", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן.", "אַתְיָא", "דִיחִידָאָה", "דְהָכָא", "כִּסְתוּמָה", "דְתַמָּן.", "וְדִיחִידָיָיא", "דְתַמָּן", "כִּסְתוּמָה", "דְהָכָא."]

abbrev impureFirst (inTent carried : Bool) : Bool := carried
abbrev impureEleazar (carried finished : Bool) : Bool := carried && finished

theorem textualCase  :
    ((words.drop 5).take 7 = ["שֶׁהֵן", "טְהוֹרוֹת", "בְּאֹהֶל", "הַמֵּת", "וּטְמֵאוֹת", "בְּמַשָּׂא", "הַזָּב."]) ∧
    (impureFirst true false = false ∧ impureFirst false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 17).take 4 = ["אַף", "בְּמַשָּׂא", "הַזָּב", "טְהוֹרוֹת."]) ∧
    (impureEleazar c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UnfinishedRuralPans
