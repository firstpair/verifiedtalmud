import VerifiedTalmud.Catalog
/-! 2:1:1–2. The first flag selects Rabbi Meir’s view; the Sages require that the strip be plowed. The fields are numbered only for the model. The verse says “your field”, so each divided field gives its own peah. -/
namespace Talmud.PeahDividersAndFodder
open Catalog

def paragraph1 : List String := ["משנה:", "וְאֵילּוּ", "מַפְסִיקִין", "לְפֵיאָה", "הַנַּחַל", "וְהַשְּׁלוּלִית", "וְדֶרֶךְ", "הַיָּחִיד", "וְדֶרֶךְ", "הָרַבִּים", "וּשְׁבִיל", "הַיָּחִיד", "וּשְׁבִיל", "הָרַבִּים", "הַקָּבוּעַ", "בִּימוֹת", "הַחַמָּה", "וּבִימוֹת", "הַגְּשָׁמִים.", "הַבּוּר", "וְהַנִּיר", "וְזֶרַע", "הַקּוֹצֵר", "לְשַׁחַת", "מַפְסִיק", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "מַפְסִיק", "אֶלָּא", "אִם", "כֵּן", "חָרַשׁ."]
def paragraph2 : List String := ["הלכה:", "וְאֵילּוּ", "מַפְסִיקִין", "לְפֵיאָה.", "שֶׁנֶּאֱמַר", "שָׁדְךָ.", "וּבִלְבַד", "שֶׁלֹּא", "יוֹצִיא", "מִשָּׂדֶה", "לַחֲבֵירָתָהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev divides (meirView plowed : Bool) := meirView || plowed
abbrev peahValid (givenFrom givenFor : Nat) := decide (givenFrom = givenFor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 6 = ["הַקּוֹצֵר", "לְשַׁחַת", "מַפְסִיק", "דִּבְרֵי", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 30).take 6 = ["אֵינוֹ", "מַפְסִיק", "אֶלָּא", "אִם", "כֵּן", "חָרַשׁ."]) ∧
    (divides v p = false ↔ v = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 2 = ["שֶׁנֶּאֱמַר", "שָׁדְךָ."] ∧
     (words.drop 42).take 5 = ["וּבִלְבַד", "שֶׁלֹּא", "יוֹצִיא", "מִשָּׂדֶה", "לַחֲבֵירָתָהּ."]) ∧
    (peahValid 1 1 = true ∧ peahValid 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahDividersAndFodder
