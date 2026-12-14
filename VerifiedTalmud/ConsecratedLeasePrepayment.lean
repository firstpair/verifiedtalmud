import VerifiedTalmud.Catalog
/-! 4:9:7. For the rental example following the exchange with Rabbi Immi, model a fixed rent and credit amounts paid in advance. This does not assign the subsequent teaching to him. Read free occupancy here as no second payment after advance payment. Assume the original rent is the only obligation. -/
namespace Talmud.ConsecratedLeasePrepayment
open Catalog

def words : List String := ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "בְעָא", "קוֹמֵי", "רִבִּי", "אִימִּי.", "הַמַּשְׂכִּיר", "בַּיִת", "לַחֲבֵירוֹ", "וְנִצְרַךְ", "לְדָמָיו.", "אָמַר", "לֵיהּ.", "לֹא", "עָלָה", "עַל", "דַּעַת", "שֶׁיָּמוּת", "בָּרָעָב.", "רִבִּי", "זְעוּרָא", "רִבִּי", "לָא", "תְּרֵיהוֹן", "אָמְרִין.", "מִיסְתִּיוֹסִיס", "כְּאוֹנֵי", "הִיא", "וְנִקְנֵית", "בְּמִקַּח.", "תַּנֵּי.", "הַמַּשְׂכִּיר", "בַּיִת", "לַחֲבֵירוֹ", "וְעָמַד", "וְהִקְדִּישׁוֹ.", "הֲרֵי", "זֶה", "דָר", "בְּתוֹכוֹ", "וּמַעֲלֶה", "שָׂכָר", "לְהֶקְדֵּשׁ.", "אֵימָתַי.", "בִּזְמַן", "שֶׁלֹּא", "הִקְדִּים", "לוֹ", "שְׂכָרוֹ.", "אֲבָל", "בִּזְמַן", "שֶׁהִקְדִּים", "לוֹ", "שְׂכָרוֹ.", "הֲרֵי", "זֶה", "דָר", "בְּתוֹכוֹ", "חִנָּם.", "בְּיוֹמוֹי", "דְרִבִּי", "מָנָא", "הַוָות", "נימורה", "בְצִיפּוֹרִין.", "וַהֲווֹן", "בְּנֵיהוֹן", "מִישְׁכּוֹנִין", "גַּבֵּין.", "מֵיאֲתַאי", "מֵיזַל", "לוֹן", "אַפִּיק", "רִבִּי", "מָנָא", "כְדוֹן", "כַּהִיא", "דְרִבִּי", "אִימִּי.", "אַמַר.", "לָא", "דַאֲנָא", "סְבַר", "כְדַעְתֵּיהּ.", "אֶלָּא", "בְגִין", "צִיפֹּרַיָיא", "דְלָא", "יַחְלְטוֹן", "בְּנֵיהוֹן."]

def stillDue (rent paid : Nat) := rent - paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 1 = ["אִימִּי."]) else
  false

theorem textualCase (rent paid : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 33).take 5 = ["הַמַּשְׂכִּיר", "בַּיִת", "לַחֲבֵירוֹ", "וְעָמַד", "וְהִקְדִּישׁוֹ."] ∧
     (words.drop 42).take 3 = ["וּמַעֲלֶה", "שָׂכָר", "לְהֶקְדֵּשׁ."] ∧
     (words.drop 46).take 5 = ["בִּזְמַן", "שֶׁלֹּא", "הִקְדִּים", "לוֹ", "שְׂכָרוֹ."]) ∧
    (0 < rent → (stillDue rent paid = rent ↔ paid = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold stillDue
  omega

theorem consequence (rent paid : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 51).take 5 = ["אֲבָל", "בִּזְמַן", "שֶׁהִקְדִּים", "לוֹ", "שְׂכָרוֹ."] ∧
     (words.drop 56).take 5 = ["הֲרֵי", "זֶה", "דָר", "בְּתוֹכוֹ", "חִנָּם."]) ∧
    (paid ≤ rent → (stillDue rent paid = 0 ↔ paid = rent)) := by
  refine ⟨by decide, ?_⟩
  unfold stillDue
  omega

end Talmud.ConsecratedLeasePrepayment
