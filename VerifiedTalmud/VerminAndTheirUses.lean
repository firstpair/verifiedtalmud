import VerifiedTalmud.Catalog
/-! 9:2:5. The first flag says a creature is useful, the second that the useless ones are kept. If even useless ones are kept when people sin, the useful are kept all the more. A fly for a wasp sting, a bedbug for a leech, a snake for skin rash, a semamit for a scorpion (the bracketed snail is left out). -/
namespace Talmud.VerminAndTheirUses
open Catalog

def words : List String := ["אֱלִיָּהוּ", "זָכוּר", "לַטּוֹב", "שָׁאַל", "לְרִבִּי", "נְהוֹרַיי", "מִפְּנֵי", "מַה", "בָּרָא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שְׁקָצִים", "וּרְמָשִׂים", "בְּעוֹלָמוֹ.", "אָמַר", "לוֹ", "לְצוֹרֶךְ", "נִבְרְאוּ", "בְּשָׁעָה", "שֶׁהַבִּרְיוֹת", "חוֹטְאִין", "הוּא", "מַבִּיט", "בָּהֶן", "וְאוֹמֵר", "מַה", "אֵלוּ", "שֶׁאֵין", "בָּהֶן", "צוֹרֶךְ", "הֲרֵי", "אֲנִי", "מְקַיְימָן", "אֵלוּ", "שֶׁיֵּשׁ", "[בָּהֶן]", "צוֹרֶךְ", "לֹא", "כָּל", "שֶׁכֵּן.", "אָמַר", "לֵיהּ", "עוֹד", "הָן", "יֵשׁ", "בָּהֶן", "צוֹרֶךְ", "זְבוּב", "לְצִירְעָה.", "פִּשְׁפֵּשׁ", "לָעֲלוּקָתָה.", "נָחָשׁ", "לַחֲפָפִית.", "[שַׁבְּלוֹן", "לְחַזִּיּוֹן].", "סְמָמִית", "לְעַקְרָב."]

abbrev spared (hasUse uselessSpared : Bool) : Bool := hasUse || uselessSpared
abbrev remedyFor (creature : String) : String := if creature = "fly" then "wasp" else if creature = "bedbug" then "leech" else if creature = "snake" then "rash" else if creature = "semamit" then "scorpion" else ""

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 0).take 1 = ["אֱלִיָּהוּ"]) else
  if p = «rabbi-nehorai» then decide ((words.drop 4).take 2 = ["לְרִבִּי", "נְהוֹרַיי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «rabbi-nehorai» = true ∧
     (words.drop 31).take 3 = ["הֲרֵי", "אֲנִי", "מְקַיְימָן"]) ∧
    (spared a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     inPassage «rabbi-nehorai» = true ∧
     (words.drop 48).take 2 = ["זְבוּב", "לְצִירְעָה."]) ∧
    (remedyFor "fly" = "wasp" ∧ remedyFor "semamit" = "scorpion" ∧ spared true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerminAndTheirUses
