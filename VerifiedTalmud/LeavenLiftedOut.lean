import VerifiedTalmud.Catalog
/-! 2:3:5–6. One fig of heave fell among a hundred. The first flag marks the view that a detrimental taste is permitted. Rabbi Yona’s answer says that even this view forbids here. -/
namespace Talmud.LeavenLiftedOut
open Catalog

def paragraph5 : List String := ["חִימֵּץ", "מִמֶּנּוּ", "לְמָקוֹם", "אַחֵר", "נַעֲשֶׂה", "זֶה", "אָסוּר", "וְזֶה", "אָסוּר.", "רִיבָה", "עַל", "הָרִאשׁוֹן", "וּבִיטְּלוֹ", "נַעֲשֶׂה", "עִיקָּר", "טְפֵילָה", "וּטְפֵילָה", "עִיקָּר.", "שְׂאוֹר", "שֶׁלְתְּרוּמָה", "שֶׁנָּפַל", "לְתוֹךְ", "הָעִיסָּה", "וְהִגְבִּיהוֹ.", "וְאַחַר", "כָּךְ", "נִתְחַמְּצָה", "הָעִיסָּה", "הֲרֵי", "זוֹ", "מוּתֶּרֶת.", "וְדִכְוָותָהּ", "תְּאֵינָה", "שֶׁל", "תְּרוּמָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה.", "הוּגְבְּהָה", "אַחַת", "מֵהֶן", "וְאַחַר", "כָּךְ", "הוּכְּרָה", "הַתְּרוּמָה", "תְּהֵא", "מוּתֶּרֶת.", "תַּמָּן", "לֹא", "הוּכָח", "הָאִיסּוּר", "בְּרַם", "הָכָא", "הוּכָח", "הָאִיסּוּר."]
def paragraph6 : List String := ["רִבִּי", "יוֹנָה", "בָּעֵי", "וְלָמָּה", "תַנִּינָן", "גְּרִיסִין", "שֶׁנִּתְבַּשְּׁלוּ", "עִם", "הָאוֹרֶז.", "אֶלָּא", "מַתְנִיתָן", "כְּמָאן", "דְּאָמַר", "נוֹתְנֵי", "טַעַם", "לִפְגָם", "מוּתָּר.", "וַאֲפִילוּ", "כְּמָאן", "דְּאָמַר", "נוֹתְנֵי", "טַעַם", "לִפְגָם", "מוּתָּר", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהוּא", "אָסוּר."]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden (detrimentalPermitted thisCase : Bool) := thisCase || !detrimentalPermitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 55).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 32).take 6 = ["תְּאֵינָה", "שֶׁל", "תְּרוּמָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה."]) ∧
    (a = 1 → b = 100 → a + b = 101) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 75).take 9 = ["נוֹתְנֵי", "טַעַם", "לִפְגָם", "מוּתָּר", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהוּא", "אָסוּר."]) ∧
    (forbidden p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LeavenLiftedOut
