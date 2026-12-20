import VerifiedTalmud.Catalog
/-! 2:5:1. Use the four parts of Moses’ reply in the discussion to unpack the single reference to the sea in the blessing. The names of the replies summarize the cited verse fragments. Keep the collective prayer to be heard distinct from the particular reply given to the fourth group. All groups share the same mention of their ancestors in the second blessing. -/
namespace Talmud.TheSecondBlessingAndTheFourReplies
open Catalog

def words : List String := ["משנה:", "עַל", "הַשְּׁנִיָיה", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "אֲבוֹתֵינוּ", "עַל", "יַם", "סוּף", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "זוֹכֵר", "הַנִּשְׁכָּחוֹת."]
def context2s5p2 : List String := ["הלכה:", "אַרְבַּע", "כִּיתִּים", "נַעֲשׂוּ", "אֲבוֹתֵינוּ", "עַל", "הַיָּם.", "אַחַת", "אוֹמֶרֶת.", "נִפּוֹל", "לַיָּם.", "וְאַחַת", "אוֹמֶרֶת.", "נַחֲזוֹר", "לְמִצְרַיִם.", "וְאַחַת", "אוֹמֶרֶת.", "נַעֲשֶׂה", "עִמָּהֶן", "מִלְחָמָה.", "וְאַחַת", "אוֹמֶרֶת.", "נְצַוֵוחַ", "כְּנֶגְדָּן.", "זוֹ", "שֶׁאָמְרָה.", "נִפּוֹל", "לַיָּם.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "הִתְיַיצְּבוּ", "וּרְאוּ", "אֶת", "יְשׁוּעַת", "יי", "וגו׳.", "וְזוֹ", "שֶׁאָמְרָה.", "נַחֲזוֹר", "לְמִצְרַיִם.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "כִּי", "אֶת", "אֲשֶׁר", "רְאִיתֶם", "אֶת", "מִצְרַיִם", "הַיּוֹם", "הַזֶּה", "וגו׳.", "וְזוֹ", "שֶׁאָמְרָה.", "נַעֲשֶׂה", "עִמָּהֶן", "מִלְחָמָה.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "יי", "יִלָּחֵם", "לָכֶם.", "וְזוֹ", "שֶׁאָמְרָה.", "נְצַוֵוחַ", "כְּנֶגְדָּן.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "וְאַתֶּם", "תַּחֲרִישׁוּן."]


inductive Proposal where
  | sea | egypt | fight | shout
  deriving DecidableEq
inductive Reply where
  | stand | noReturn | divineBattle | silence
  deriving DecidableEq
def answer : Proposal → Reply
  | .sea => .stand
  | .egypt => .noReturn
  | .fight => .divineBattle
  | .shout => .silence
def blessing (_ : Proposal) : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context2s5p2.drop 28).take 3 = ["אָמַר", "לָהֶן", "מֹשֶׁה."]) else
  false

theorem distinctReplies (a b : Proposal) :
    (inPassage «moses» = true ∧
     (context2s5p2.drop 1).take 6 = ["אַרְבַּע", "כִּיתִּים", "נַעֲשׂוּ", "אֲבוֹתֵינוּ", "עַל", "הַיָּם."] ∧
     (context2s5p2.drop 31).take 6 = ["הִתְיַיצְּבוּ", "וּרְאוּ", "אֶת", "יְשׁוּעַת", "יי", "וגו׳."] ∧
     (context2s5p2.drop 44).take 9 = ["כִּי", "אֶת", "אֲשֶׁר", "רְאִיתֶם", "אֶת", "מִצְרַיִם", "הַיּוֹם", "הַזֶּה", "וגו׳."] ∧
     (context2s5p2.drop 61).take 3 = ["יי", "יִלָּחֵם", "לָכֶם."] ∧
     (context2s5p2.drop 71).take 2 = ["וְאַתֶּם", "תַּחֲרִישׁוּן."] ∧
     (words.drop 5).take 10 = ["מִי", "שֶׁעָנָה", "אֶת", "אֲבוֹתֵינוּ", "עַל", "יַם", "סוּף", "הוּא", "יַעֲנֶה", "אֶתְכֶם"]) ∧
    (answer a = answer b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem commonInvocation (a : Proposal) :
    (inPassage «moses» = true ∧
     (context2s5p2.drop 1).take 6 = ["אַרְבַּע", "כִּיתִּים", "נַעֲשׂוּ", "אֲבוֹתֵינוּ", "עַל", "הַיָּם."] ∧
     (context2s5p2.drop 71).take 2 = ["וְאַתֶּם", "תַּחֲרִישׁוּן."] ∧
     (words.drop 1).take 4 = ["עַל", "הַשְּׁנִיָיה", "הוּא", "אוֹמֵר"] ∧
     (words.drop 15).take 5 = ["וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה."]) ∧
    ((answer a = .silence ↔ a = .shout) ∧ blessing a = blessing .sea) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSecondBlessingAndTheFourReplies
