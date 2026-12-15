import VerifiedTalmud.Catalog
/-! 8:4:1–2. The flags mark that she smelled food and that she has recovered. She is fed until she recovers. The flags mark that she was first given a dip in the sauce and that she recovered from it. If not, she is given of the forbidden food itself. Two pregnant women then came before Rebbi Tarphon (Rabbi Tarfon). -/
namespace Talmud.PregnantWomanWhoSmelledFood
open Catalog

def paragraph1 : List String := ["משנה:", "עוּבְּרָה", "שֶׁהֵרִיחָה", "מַאֲכִילִין", "אוֹתָהּ", "עַד", "שֶׁתָּשׁוּב", "נַפְשָׁהּ.", "חוֹלֶה", "מַאֲכִילִין", "אוֹתוֹ", "עַל", "פִּי", "בְּקִיאִין.", "וְאִם", "אֵין", "שָׁם", "בְּקִיאִין", "מַאֲכִילִין", "אוֹתוֹ", "עַל", "פִּי", "עַצְמוֹ", "עַד", "שֶׁיֹּאמַר", "דַּיי:"]
def paragraph2 : List String := ["הלכה:", "בַּתְּחִילָּה", "תוֹחְבָהּ", "בָּרוֹטֶב.", "אִם", "שָׁבָה", "נַפְשָׁהּ", "הֲרֵי", "יָפֶה.", "וְאִם", "לָאו", "נוֹתְנִין", "לָהּ", "מִגּוּפוֹ", "שֶׁלְאִיסּוּר.", "שְׁתֵּי", "עוֹבְרוֹת", "בָּאוּ", "לִפְנֵי", "רִבִּי", "טַרְפוֹן.", "שְׁלַח", "לְגַבּוֹן", "תְּרֵין", "תַּלְמִידִים.", "אֲמַר", "לוֹן.", "אָזְלוֹן", "וְאָמְרוֹן", "לוֹן.", "צוֹמָא", "רַבָּה", "הוּא.", "אָמְרוּן", "לְקַדְמִיָיא", "וּשְׁדַךְ.", "וְקָרוּי", "עֲלוֹי", "מִבֶּטֶן", "אִמִי", "אֵלִי", "אָתָּה.", "אָמְרִין", "לְתִינְיָינָא", "וְלָא", "שְׁדַךְ.", "וְקָרוּן", "עֲלוֹי", "זוֹרוּ", "רְשָׁעִים", "מֵרָחֶם", "תָּעוּ", "מִבֶּטֶן", "דּוֹבְרֵי", "כָזָב."]

def words : List String := paragraph1 ++ paragraph2
abbrev feedPregnant (smelled recovered : Bool) : Bool := smelled && !recovered
abbrev giveForbiddenItself (dippedInSauce recovered : Bool) : Bool := dippedInSauce && !recovered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 45).take 2 = ["רִבִּי", "טַרְפוֹן."]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 5 = ["מַאֲכִילִין", "אוֹתָהּ", "עַד", "שֶׁתָּשׁוּב", "נַפְשָׁהּ."]) ∧
    (feedPregnant s r = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 35).take 6 = ["וְאִם", "לָאו", "נוֹתְנִין", "לָהּ", "מִגּוּפוֹ", "שֶׁלְאִיסּוּר."]) ∧
    (giveForbiddenItself d r = true ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.PregnantWomanWhoSmelledFood
