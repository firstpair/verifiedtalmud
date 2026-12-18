import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:3:4. Samuel bar Naḥman reconciles the two labels for Yitra through conversion.
MODEL: Treat both labels as descriptions at distinct times, with the new designation applying from conversion. No chronology of the written sources inferred.
-/
namespace Talmud.YitraDoubleDesignation
open Catalog

def test (v : Person) (earlier later change : Nat) := v=«rabbi-shmuel-b-nahmani» ∧ earlier<change ∧ change≤later

def attribution4 : List String := ["כָּתוּב", "אֶחָד", "אוֹמֵר.", "וּשְׁמוֹ", "יִתְרָא", "הַיִּשְׂרְאֵלִי.", "וְכָתוּב", "אַחֵר", "אוֹמֵר.", "יֶתֶר", "הַיִּשְׁמְעֵאלִי.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "אוֹמֵר.", "יִשְׁמְעֵאלִי", "הָיָה.", "וְאַתְּ", "אוֹמֵר", "יִשְׂרְאֵלִי.", "אֶלָּא", "שֶׁנִּכְנַס", "לְבֵית", "דִּינוֹ", "שֶׁלִּישַׁעְיָה", "וּמְצָאוֹ", "יוֹשֵׁב", "וְדוֹרֵשׁ", "פְּנוּ", "אֵלַי", "וְהִוָּשְׁעוּ", "כָּל", "אַפְסֵי", "אָרֶץ.", "וְנִתְגַּיֵיר.", "וְנָתַן", "לוֹ", "אֶת", "בִּתּוֹ.", "וְרַבָּנִין", "אָמְרִין.", "יִשְׂרְאֵלִי", "הָיָה.", "וְאַתְּ", "אוֹמֵר", "יִשְׁמְעֵאלִי.", "אֶלָּא", "שֶׁחָגַר", "מָתְנָיו", "כְּיִשְׁמְעֵאלִי", "וְנָעַץ", "אֶת", "הַחֶרֶב", "בְּבֵית", "דִּין.", "אוֹ", "נַהֲרוֹג", "אוֹ", "נֶהֱרַג", "אוֹ", "נְקַיֵים", "דִּבְרֵי", "רִבִּי.", "כָּל", "מִי", "שֶׁהוּא", "עוֹבֵר", "עַל", "הֲלָכָה", "זוֹ", "בְּחֶרֶב", "זוֹ", "אֲנִי", "הוֹרְגוֹ.", "עַמּוֹנִי", "וְלֹא", "עַמּוֹנִית.", "מוֹאָבִי", "וְלֹא", "מוֹאָבִית.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "אֲנִי", "אֵין", "לִי", "אֶלָּא", "מִשְׁנָה.", "וַתָּשָׁב", "נָעֳמִי", "וְרוּת", "הַמּוֹאָבִיָּה", "כַלָּתָהּ", "עִמָּהּ", "הַשָּׁבָה", "מִשְּׂדֵה", "מוֹאָב.", "זוֹ", "הִיא", "שֶׁשָּׁבָה", "מִשְּׂדֵה", "מוֹאָב", "תְּחִילָּה.", "אֲחוֹרֵי", "אָמַר", "לָהּ.", "וַתַּעַזְבִי", "אָבִיךְ", "וְאִמֵּךְ.", "אָמַר", "לָהּ.", "אִילּוּ", "בָאָת", "אֶצְלֵינוּ", "מֵאֶתְמוֹל", "שִׁלְשׁוֹם", "לֹא", "הַיִינוּ", "מְקַבְּלִין", "אוֹתָךְ."]

def participant (p : Person) : Bool :=
  if p = «yeter-hayishmaelit» then decide ((attribution4.drop 9).take 2 = ["יֶתֶר", "הַיִּשְׁמְעֵאלִי."]) else
  if p = «isaiah» then decide ((attribution4.drop 25).take 1 = ["שֶׁלִּישַׁעְיָה"]) else
  if p = «naomi» then decide ((attribution4.drop 92).take 1 = ["נָעֳמִי"]) else
  if p = «ruth» then decide ((attribution4.drop 93).take 1 = ["וְרוּת"]) else
  false

theorem criterion (e l : Nat) :
    (participant «yeter-hayishmaelit» = true ∧
     participant «isaiah» = true ∧
     participant «naomi» = true ∧
     participant «ruth» = true) ∧
    ((∃ c, test «rabbi-shmuel-b-nahmani» e l c) ↔ e<l) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨c,_,h,k⟩
    omega
  · intro h
    exact ⟨l,rfl,by omega⟩

theorem boundary (e l c : Nat) (_h : test «rabbi-shmuel-b-nahmani» e l c) :
    (participant «yeter-hayishmaelit» = true ∧
     participant «isaiah» = true ∧
     participant «naomi» = true ∧
     participant «ruth» = true) ∧
    (test «rabbi-shmuel-b-nahmani» e l (c+1) ∨ c=l) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.YitraDoubleDesignation
