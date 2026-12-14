import VerifiedTalmud.Catalog
/-! 3:4:5–6. A true flag means the wine was good. The epithet contrasts a worthy father with an unworthy son. A true flag means the fruit is returned to a place exempt from tithes. The discussion sets the two cases apart on this point alone. -/
namespace Talmud.VinegarSonOfWine
open Catalog

def paragraph5 : List String := ["וַהֲוָה", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "צְוַוח", "לֵיהּ", "חַלָּא", "בַּר", "חַמְרָא.", "אֲמַר", "לֵיהּ", "לָמָּה", "אַתְּ", "צְוַוח", "לִי", "כֵן.", "אָמַר", "לֵיהּ", "עַד", "דַּעֲרַקְתְּ", "וַאֲזַלְתְּ", "לָךְ", "לְלַדוֹקֵיָא.", "אָמַר", "לֵיהּ", "וְלֹא", "קוֹצִין", "כְּסִיחִין", "כִּסַּחְתִּי.", "אָמַר", "לֵיהּ", "וְלָא", "הֲוָה", "לֵילֵךְ", "לָךְ", "לְסוֹף", "הָעוֹלָם", "לְהַנִּיחַ", "בַּעַל", "הַּגִּינָּה", "שֶׁיִּקּוֹץ", "אֶת", "קוֹצִין."]
def paragraph6 : List String := ["נִתְגַּלְגְּלָה", "מֵאֵילֶיהָ", "מַהוּ", "מַחֲזָּרָתָהּ", "כְּמַה", "דְתֵימַר", "תַּמָּן", "מַחֲזִירָן", "לִמְקוֹמָן", "וְאוֹכֵל.", "וְאוֹף", "הָכָא", "כֵן.", "תַּמָּן", "בְּמַחֲזִירָן", "בְּמָקוֹם", "פְּטוֹר.", "בְּרַם", "הָכָא", "בְּמַחֲזִירָן", "לְמָקוֹם", "חִייוּב.", "מַה", "דָמִי", "לָהּ", "הָיָה", "עוֹמֵד", "בְּרֹאשׁ", "הַתְּאֵינָה", "מַה", "אַתְּ", "עֲבִיד", "לָהּ", "כְּעוֹמֵד", "בָּעִיר", "כְּעוֹמֵד", "בַּשָּׂדֶה.", "יֵיבָא", "כְהָדָא", "הָיָה", "עוֹמֵד", "בָּעִיר", "וְאָמַר", "יוֹדֵעַ", "אֲנִי", "שֶׁהַפּוֹעֲלִין", "שׁוֹכְחִין", "עוֹמֶר", "שֶׁבְּמָקוֹם", "פְּלוֹנִי", "וּשְׁכָחוּהוּ", "אֵינָהּ", "שִׁכְחָה.", "הָיָה", "עוֹמֵד", "בַּשָּׂדֶה", "וְאָמַר", "יוֹדֵעַ", "אֲנִי", "שֶׁהַפּוֹעֲלִין", "שׁוֹכְחִין", "עוֹמֶר", "שֶׁבְּמָקוֹם", "פְּלוֹנִי", "וּשְׁכָחוּהוּ", "הֲרֵי", "זֶה", "שִׁכְחָה", "דִּכְתִיב", "בַּשָּׂדֶה", "וְשָׁכַחְתָּ", "וְלֹא", "בָּעִיר", "וְשָׁכַחְתָּ."]

def words : List String := paragraph5 ++ paragraph6
abbrev rebuke (father son : Bool) := father && !son
abbrev mayEat (toExemptPlace : Bool) := toExemptPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 2).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 7).take 3 = ["חַלָּא", "בַּר", "חַמְרָא."]) ∧
    (rebuke f s = true ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 57).take 4 = ["תַּמָּן", "בְּמַחֲזִירָן", "בְּמָקוֹם", "פְּטוֹר."] ∧
     (words.drop 61).take 5 = ["בְּרַם", "הָכָא", "בְּמַחֲזִירָן", "לְמָקוֹם", "חִייוּב."]) ∧
    (mayEat a ≠ mayEat b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VinegarSonOfWine
