import VerifiedTalmud.Catalog
/-! 3:3:3–4. Bar Kappara retains the presumption in the delivery case even at a hypothetical age of two hundred. Death is not established by these numbers. The advance condition immediately restricts eating teruma. Ordinary delivery relies on continued life until death. Compare the respective disqualifications. -/
namespace Talmud.BarKapparaAndTheLastHour
open Catalog

def paragraph3 : List String := ["תַּנֵּי", "בַּר", "קַפָּרָא.", "אֲפִילוּ", "הִנִּיחוֹ", "בֶּן", "מֵאָה", "שָׁנָה", "וְעָשָׂה", "בַדֶּרֶךְ", "עוֹד", "מֵאָה", "שָׁנָה", "נוֹתְנוֹ", "לָהּ", "בְּחֶזְקַת", "שֶׁהוּא", "קַיָים."]
def paragraph4 : List String := ["וְלֹא", "כֵן", "תַּנֵּי.", "מְנַיִין", "הָאוֹמֵר", "לְאִשְׁתּוֹ.", "הֲרֵי", "זֶה", "גִּיטֵּיךְ", "לִפְנֵי", "מִיתָתִי", "שָׁעָה", "אַחַת.", "וְכֵן", "הָאוֹמֵר", "לְשִׁפְחָתוֹ.", "הֲרֵי", "שְׁטָר", "שִׁחְרוּרֵיךְ", "לִפְנֵי", "מִיתָתִי", "שָׁעָה", "אַחַת.", "שֶׁהִיא", "אֲסוּרָה", "לוֹכַל", "בַּתְּרוּמָה", "מִיַּד.", "תַּמָּן", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִתְקַלְקְלָה.", "בְּרַם", "הָכָא", "לִכְשֶׁיָּמוֹת", "הִיא", "מִתְקַלְקֶלֶת."]

def words : List String := paragraph3 ++ paragraph4
abbrev barred375 (advance death : Bool) := advance || death

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 3).take 10 = ["אֲפִילוּ", "הִנִּיחוֹ", "בֶּן", "מֵאָה", "שָׁנָה", "וְעָשָׂה", "בַדֶּרֶךְ", "עוֹד", "מֵאָה", "שָׁנָה"]) ∧
    (100 + 100 = 200 ∧ barred375 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 46).take 9 = ["תַּמָּן", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִתְקַלְקְלָה.", "בְּרַם", "הָכָא", "לִכְשֶׁיָּמוֹת", "הִיא", "מִתְקַלְקֶלֶת."]) ∧
    (barred375 true d ≠ barred375 false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BarKapparaAndTheLastHour
