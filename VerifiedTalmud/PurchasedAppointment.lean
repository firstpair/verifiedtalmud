import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:3:17. The two honors are rising before him and calling him Rabbi. They do exactly when both or neither bought the office. Rabbi Immi applied the verse to such appointees. -/
namespace Talmud.PurchasedAppointment
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "מֵיקִיל", "לָאִילֵּין", "דְּמִיתְמַנֵּיי", "בִּכְסַף.", "רִבִּי", "אִימִּי", "קָרָא", "עֲלֵיהוֹן", "אֱלֹהֵי", "כֶסֶף", "וֵאלֹהֵי", "זָהָב", "לֹא", "תַעֲשׂוּ", "לָכֶם.", "אָמַר", "רִבִּי", "יֹאשִׁיָּה", "וְטַלִּית", "שֶׁעָלָיו", "כְּמַרְדָּעַת", "שֶׁלְחֲמוֹר.", "אָמַר", "רִבִּי", "שִׁיָין.", "זֶה", "שֶׁהוּא", "מִתְמַנֶּי", "בְּכֶסֶף", "אֵין", "עוֹמְדִין", "מִפָּנָיו", "וְאֵין", "קוֹרִין", "אוֹתוֹ", "רִבִּי.", "וְהַטַּלִּית", "שֶׁעָלָיו", "כְּמַרְדָּעַת", "שֶׁלַּחֲמוֹר.", "רִבִּי", "זְעִירָא", "וְחַד", "מִן", "רַבָּנִן", "הֲווֹן", "יְתִיבִין.", "עֲבַר", "חַד", "מִן", "אִילֵּין", "דְּמִיתְמַנֵּי", "בִּכְסַף.", "אֲמַר", "יָתֵיהּ", "דְמִן", "רַבָּנִין", "לְרִבִּי", "זְעִירָא.", "נַעֲבִיד", "נַפְשָׁן", "תַּנָּיֵי", "וְלָא", "נֵיקוֹם", "לוֹן", "מִקּוֹמוֹי."]

abbrev honors (bought : Bool) : Nat := if bought then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 1 = ["אִימִּי"]) else
  if p = «rav-zera» then decide ((words.drop 43).take 1 = ["זְעִירָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «mana-purchased-appointment» then decide ((words.drop 0).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 18).take 2 = ["רִבִּי", "יֹאשִׁיָּה"]) else
  if p = «rebbi-ashian» then decide ((words.drop 25).take 2 = ["רִבִּי", "שִׁיָין."]) else
  false

theorem textualCase (b : Bool) :
    (participant «mana-purchased-appointment» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rebbi-ashian» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 31).take 7 = ["אֵין", "עוֹמְדִין", "מִפָּנָיו", "וְאֵין", "קוֹרִין", "אוֹתוֹ", "רִבִּי."]) ∧
    (honors b = 0 ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (participant «mana-purchased-appointment» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rebbi-ashian» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 7 = ["אֱלֹהֵי", "כֶסֶף", "וֵאלֹהֵי", "זָהָב", "לֹא", "תַעֲשׂוּ", "לָכֶם."]) ∧
    (honors a = honors b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PurchasedAppointment
