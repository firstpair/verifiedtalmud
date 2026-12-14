import VerifiedTalmud.Catalog
/-! 6:4:2–3. The flags mark a widow and a divorcee; each is forbidden, whether from betrothal or marriage. The flags mark an adult woman, one injured by wood, and their lenient view. They allow the adult but agree on the injured woman; the other version reverses the two. Rebbi Eleazar (רבי לעזר) is not linked, since the passage does not settle which Eleazar he is. -/
namespace Talmud.HighPriestWidowAndAdultWoman
open Catalog

def paragraph2 : List String := ["הלכה:", "כֹּהֵן", "גָּדוֹל", "לֹא", "יִשָּׂא", "אֶת", "הָאַלְמָנָה", "כול׳.", "אַלְמָנָה", "לֹא", "יִקָּח.", "בֵּין", "מִן", "הָאֵירוּסִין", "בֵּין", "מִן", "הַנִּישּׂוּאִין.", "גְּרוּשָׁה", "לֹא", "יִקָּח.", "בֵּין", "מִן", "הָאֵירוּסִין", "בֵּין", "מִן", "הַנִּישּׂוּאִין."]
def paragraph3 : List String := ["לֹא", "יִשָּׂא", "אֶת", "הַבּוֹגֶרֶת", "רִבִּי", "לְעָזָר", "וְרִבִּי", "שִׁמְעוֹן", "מַכְשִׁירִין", "בְּבוֹגֶרֶת.", "שָׁוִין", "שֶׁלֹּא", "יִקַּח", "אֶת", "מוּכַּת", "עֵץ.", "מַה", "בֵין", "בּוֹגֶרֶת", "מַה", "בֵּין", "מוּכַּת", "עֵץ.", "בּוֹגֶרֶת", "כָּלוּ", "בְתוּלֶיהָ", "בְמֵעֶיהָ.", "מוּכַּת", "עֵץ", "יָצְאוּ", "בְתוּלֶיהָ", "לַחוּץ.", "וְאִית", "דִּמְחַלְּפִין.", "לֹא", "יִשָּׂא", "אֶת", "מוּכַּת", "עֵץ.", "רִבִּי", "לְעָזָר", "וְרִבִּי", "שִׁמְעוֹן", "מַכְשִׁירִין", "בְּמוּכַּת", "עֵץ.", "וְשָׁוִין", "שֶׁלֹּא", "יִשָּׂא", "אֶת", "הַבּוֹגֶרֶת.", "מַה", "בֵין", "בּוֹגֶרֶת", "מַה", "בֵּין", "מוּכַּת", "עֵץ.", "בּוֹגֶרֶת", "עָבְרוּ", "יְמֵי", "הַנְּעוּרִים.", "מוּכַּת", "עֵץ", "לֹא", "עָבְרוּ", "יְמֵי", "הַנְּעוּרִים."]

def words : List String := paragraph2 ++ paragraph3
abbrev forbidden (widow divorcee : Bool) : Bool := widow || divorcee
abbrev mayMarryHP (adult woodInjured lenient : Bool) : Bool := !woodInjured && (!adult || lenient)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 2 = ["וְרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (w d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 6 = ["אַלְמָנָה", "לֹא", "יִקָּח.", "בֵּין", "מִן", "הָאֵירוּסִין"]) ∧
    (forbidden w d = false ↔ w = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (a l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 5 = ["שָׁוִין", "שֶׁלֹּא", "יִקַּח", "אֶת", "מוּכַּת"]) ∧
    (mayMarryHP a true l = false ∧ (mayMarryHP true false l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.HighPriestWidowAndAdultWoman
