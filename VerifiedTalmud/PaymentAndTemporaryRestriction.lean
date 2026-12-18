import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7:1:12. Compare the two stated grounds for exemption in cases carrying karet. The possibility of a later permission is the disputed feature. -/
namespace Talmud.PaymentAndTemporaryRestriction
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "אֵין", "בֵּין", "שַׁבָּת", "לְיוֹם", "הַכִּיפּוּרִים", "אֶלָּא", "שֶׁזֶּה", "זְדוֹנוֹ", "בִּידֵי", "אָדָם", "וְזֶה", "זְדוֹנוֹ", "בְּהִיכָּרֵת.", "הָא", "בְתַשְׁלוּמִין", "זֶה", "וְזֶה", "שָׁוִין.", "מַתְנִיתָא", "דְרִבִּי", "נְחוֹנְיָה", "בֶּן", "הַקָּנָה", "דְּתַנֵּי", "רִבִּי", "נְחוֹנְיָה", "בֶּן", "הַקָּנָה", "אוֹמֵר", "יוֹם", "הַכִּיפּוּרִים", "כְּשַׁבָּת", "לְתַשְׁלוּמִין.", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "מְנַסְּיָא", "אוֹמֵר", "כִּמְחוּיָיבֵי", "כְרִיתוּת", "כָּךְ", "חַיְיבֵי", "מִיתוֹת", "בֵּית", "דִּין.", "מַה", "בֵּינֵיהוֹן.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "אֲבִינָא", "אָמַר", "נַעֲרָה", "נִדָּה", "בֵּינֵיהוֹן.", "אָמַר", "רִבִּי", "מָנָא", "אוּף", "אָחוֹת", "אִשְׁתּוֹ", "בֵּינֵיהוֹן.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "נְחוֹנְיָה", "בֶּן", "הַקָּנָה", "מַה", "שַׁבָּת", "אֵין", "לָהּ", "הֵיתֵר", "אַחַר", "אִיסּוּרָהּ", "וְיוֹם", "הַכִּיפּוּרִים", "אֵין", "לוֹ", "הֵיתֵר", "אַחַר", "אִיסּוּרוֹ.", "וְזוֹ", "הוֹאִיל", "וְיֵשׁ", "לָהּ", "הֵיתֵר", "אַחַר", "אִיסּוּרָהּ", "מְשַׁלֵּם.", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "מְנַסְּיָא", "אָמַר", "שַׁבָּת", "יֵשׁ", "בָּהּ", "כָּרֵת", "וְיוֹם", "הַכִּיפּוּרִים", "יֵשׁ", "בּוֹ", "כָּרֵת", "וְזוֹ", "הוֹאִיל", "וְיֵשׁ", "בּוֹ", "כָּרֵת", "אֵינוֹ", "מְשַׁלֵּם."]

def pay (p : Person) (temporary : Bool) := decide (p = «rabbi-nehunya-b-hakanah») && temporary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 26).take 4 = ["רִבִּי", "נְחוֹנְיָה", "בֶּן", "הַקָּנָה"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 35).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "מְנַסְּיָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 49).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-avina» then decide ((words.drop 51).take 3 = ["בְשֵׁם", "רִבִּי", "אֲבִינָא"]) else
  if p = «mana-terumot-payment» then decide ((words.drop 59).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem separation (t : Bool) :
    (participant «rav-aha» = true ∧
     participant «rabbi-avina» = true ∧
     participant «mana-terumot-payment» = true) ∧
    ((inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 85).take 8 = ["וְזוֹ", "הוֹאִיל", "וְיֵשׁ", "לָהּ", "הֵיתֵר", "אַחַר", "אִיסּוּרָהּ", "מְשַׁלֵּם."] ∧
     (words.drop 98).take 9 = ["שַׁבָּת", "יֵשׁ", "בָּהּ", "כָּרֵת", "וְיוֹם", "הַכִּיפּוּרִים", "יֵשׁ", "בּוֹ", "כָּרֵת"]) ∧
    (pay «rabbi-nehunya-b-hakanah» t ≠ pay «rabbi-shimon-b-menasya» t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem common  :
    (participant «rav-aha» = true ∧
     participant «rabbi-avina» = true ∧
     participant «mana-terumot-payment» = true) ∧
    ((inPassage «rabbi-nehunya-b-hakanah» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 31).take 4 = ["יוֹם", "הַכִּיפּוּרִים", "כְּשַׁבָּת", "לְתַשְׁלוּמִין."] ∧
     (words.drop 80).take 5 = ["אֵין", "לוֹ", "הֵיתֵר", "אַחַר", "אִיסּוּרוֹ."]) ∧
    (pay «rabbi-nehunya-b-hakanah» false = false ∧ pay «rabbi-shimon-b-menasya» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaymentAndTemporaryRestriction
