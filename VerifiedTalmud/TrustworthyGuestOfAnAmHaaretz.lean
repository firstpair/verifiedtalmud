import VerifiedTalmud.Catalog
/-! 2:2:1–2. The flags say he tithes and that he is a guest of an am haäreẓ. Rebbi Jehudah holds that the guest may be trustworthy; on either view one who does not tithe is not. Each pair says whether the produce was bought and whether it is for sale: what he eats, what he sells of his own gathering, and what he buys in order to sell. Buying to eat is already “what he eats”, so it is no separate clause. -/
namespace Talmud.TrustworthyGuestOfAnAmHaaretz
open Catalog

def paragraph1 : List String := ["משנה:", "הַמְקַבֵּל", "עָלָיו", "לִהְיוֹת", "נֶאֱמָן", "מְעַשֵּׂר", "אֶת", "שֶׁהוּא", "אוֹכֵל", "וְאֶת", "שֶׁהוּא", "מוֹכֵר", "וְאֶת", "שֶׁהוּא", "לוֹקֵחַ", "וְאֵינוֹ", "מִתְאָרֵחַ", "אֶצֶל", "עַם", "הָאָרֶץ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "הַמִּתְאָרֵחַ", "אֶצֶל", "עַם", "הָאָרֶץ", "נֶאֱמָן.", "אָמְרוּ", "לוֹ", "עַל", "עַצְמוֹ", "אֵינוֹ", "נֶאֱמָן", "כֵּיצַד", "יְהֵא", "נֶאֱמָן", "עַל", "שֶׁל", "אֲחֵרִים."]
def paragraph2 : List String := ["הלכה:", "מַה", "שֶׁהוּא", "לוֹקֵחַ", "עַל", "מְנָת", "לֶאֱכוֹל.", "וְהָא", "תַנֵּינָן", "אֶת", "שֶׁהוּא", "אוֹכֵל.", "אֶלָּא", "אֶת", "שֶׁהוּא", "לוֹקֵחַ", "עַל", "מְנָת", "לִמְכּוֹר.", "וְהָתַנֵּינָן", "אֶת", "שֶׁהוּא", "מוֹכֵר", "אֶלָּא", "אֶת", "שֶׁהוּא", "לוֹקֵחַ", "עַל", "מְנָת", "לִמְכּוֹר", "אֶת", "שֶׁהוּא", "מוֹכֵר", "מִפֵּירוֹת", "מִכְנָסוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev trustworthy (sage : Person) (tithes guest : Bool) : Bool := tithes && (decide (sage = «rabbi-yehudah-b-ilai») || !guest)
abbrev clauses : List (Bool × Bool) := [(false, false), (false, true), (true, true)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 7 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "הַמִּתְאָרֵחַ", "אֶצֶל", "עַם", "הָאָרֶץ"]) ∧
    (trustworthy «rabbi-yehudah-b-ilai» true true = true ∧ trustworthy «rabbi-yehudah-b-ilai» false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 64).take 10 = ["אֶת", "שֶׁהוּא", "לוֹקֵחַ", "עַל", "מְנָת", "לִמְכּוֹר", "אֶת", "שֶׁהוּא", "מוֹכֵר", "מִפֵּירוֹת"]) ∧
    (clauses.length = 3 ∧ (true, false) ∉ clauses) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrustworthyGuestOfAnAmHaaretz
