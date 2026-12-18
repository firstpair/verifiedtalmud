import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Jerusalem Talmud Yoma 5:1:3,5. Compare the words naming Yose
and encode the two conditional answers to Joshua ben Levi’s question.
Keep four answers in order: another may enter, another may scoop,
a personal measure is made, any hands may serve. The text does not
resolve the initial question. English here means the unrevised witness. -/
namespace Talmud.IncenseHands
open Catalog

def firstName : List String := ["יוֹסֶי", "בֶּן", "חֲנִינָה"]
def secondName : List String := ["יוֹסֶי", "בֶּן", "חֲנִינָה"]
def alternative : List String := ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]
def positiveClause : List String := ["אִין", "תֵּימַר.", "חָפְנַיִם", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ."]
def negativeClause : List String := ["אִין", "תֵּימַר.", "חָפְנַיִם", "לֹא", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ."]

def answers (questioner : Person) (vessel : Bool) (enter scoop measure anyHands : Bool) :=
  questioner = «rabbi-yehoshua-b-levi» ∧
  if vessel then enter = false ∧ scoop = false ∧ measure = true ∧ anyHands = false
  else enter = true ∧ scoop = true ∧ measure = false ∧ anyHands = true
def attribution3 : List String := ["דְּאִיתְפַּלְּגוֹן.", "פִיטְּמָהּ", "בַחוּלִין.", "רִבִּי", "יוֹסֶה", "בֶּן", "חֲנִינָה", "אָמַר.", "פְּסוּלָה.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "כְּשֵׁירָה.", "מַה", "טַעֲמָא", "דְרִבִּי", "יוֹסֶי", "בַּר", "חֲנִינָה.", "קוֹדֶשׁ", "הִיא.", "שֶׁתְּהֵא", "הֲבָאֲתָהּ", "בַּקוֹדֶשׁ.", "מַה", "טַעֲמָא", "דְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "קוֹדֶשׁ", "הִיא.", "שֶׁתְּהֵא", "בָאָה", "מִתְּרוּמַת", "הַלִּישְׁכָּה.", "אָמַר", "רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אַתְיָא", "דְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל", "וּדְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְרִבִּי", "יוֹחָנָן.", "דְּתַנִּינָן.", "הַמַּקְדִּישׁ", "נְכָסָיו", "וְהָיוּ", "בָּהֶן", "דְּבָרִים", "רְאוּיִין", "לְקָרְבְּנוֹת", "צִיבּוּר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "קְטוֹרֶת.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה.", "תִּיפְתָּר", "בְּאוֹמָּן", "מִשֶּׁל", "בֵּית", "אֶבְטִינָס", "[שֶׁהָיָה", "נוֹטֵל", "בִּשְׂכָרוֹ", "קְטוֹרֶת.]", "וּדְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל.", "דְּאָמַר", "רִבִּי", "חוּנָה", "בְשֵׁם", "שְׂמוּאֵל.", "מַכְתֶּשֶׁת", "עָשׂוּ", "אוֹתָהּ", "כְּלִי", "שָׁרֵת", "לַקּוֹדֶשׁ.", "אָמַר", "רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אָמְרָהּ", "רִבִּי", "חוּנָה", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "דָּבָר", "שֶׁקָּדַשׁ", "בְּכֶלִי", "נִפְדֶּה.", "אָמַר", "לֵיהּ.", "וְלָאו", "שְׁמוּאֵל", "הוּא.", "וּשְׁמוּאֵל", "אָמַר.", "קַל", "הוּא", "בְמוֹתָר.", "דְּאִיתְפַּלְּגוֹן.", "הוֹתִירוּ", "תְמִידִין.", "שְׁמוּאֵל", "אָמַר.", "נִפְדִּין", "כִתְמִימִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "נִפְדִּין", "כִפְסוּלֵי", "הַמּוּקְדָּשִׁין.", "הוֹתִירוּ", "שְׂעִירִים.", "עַל", "דַּעְתֵּיהּ", "דִּשְׁמוּאֵל.", "אִם", "עוֹלָה", "נִפְדִּית", "לֹא", "כָּל", "שֶׁכֵּן", "חַטָּאת.", "עַל", "דַּעְתֵּיהּ", "דִּרִבִּי", "יוֹחָנָן", "רִבִּי", "זְעוּרָא", "אָמַר.", "יִרִעוּ.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "מְקַיְיצִים", "בָּהּ", "אֶת", "הַמִּזְבֵּחַ.", "וְקַשְׁיָא.", "יֵשׁ", "חַטָּאת", "קְרֵיבָה", "עוֹלָה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "שַׁנְיָא", "הִיא.", "שֶׁאֶין", "קָרְבְּנוֹת", "צִיבּוּר", "נִקָבָּעִין", "אֶלָּא", "בִשְׁחִיטָה.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "תְּרַדְיוֹן.", "תְּנַיי", "בֵית", "דִּין", "הוּא", "עַל", "הַמּוֹתָרוֹת", "שֶׁיִּקְרְבוּ", "עוֹלוֹת."]
def attribution5 : List String := ["תַּמָּן", "אַתְּ", "אָמַר.", "מְלֹא", "קֻמְצוֹ", "בְּקֻמְצוֹ.", "וְהָכָא", "אַתְּ", "אָמַר", "מְלֹא", "קוּמְצוֹ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מַה", "לְהַלָּן", "קוֹמֶץ", "הֶחָסֵר", "פָּסוּל", "וְהָכָא", "קוֹמֶץ", "הֶחָסֵר", "פָּסוּל.", "חָפְנַיִם", "מָהוּ", "שֶׁיּיֵעָשֶׂה", "כִכְלִי", "שָׁרֵת", "לְקַדֵּשׁ.", "אַחֵר", "מָהוּ", "שֶׁיַּחְפּוֹן", "וְיִתֵּן", "לְתוֹךְ", "חָפְנָיו.", "מָהוּ", "שֶׁיַּעֲשֶׂה", "מִידָּה", "לְחָפְנָיו.", "בְּכָל", "חָפְנַיִם", "מְשַׁעֲרִין", "אוֹ", "אֵין", "מְשַׁעֲרִין", "אֶלָּא", "בְחָפְנָיו.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "שָׁאַל.", "חָפַן", "וָמֵת.", "אָחֵר", "מָהוּ", "שֶׁיִיכָּנֵס", "בְּחָפְנָיו.", "אִין", "תֵּימַר.", "חָפְנַיִם", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ.", "הָדָא", "אָמְרָה.", "חָפַן", "וָמֵת", "אֵין", "אָחֵר", "נִכְנַס", "בְּחָפְנָיו.", "אֵין", "אַחֵר", "חוֹפֵן", "וְנוֹתֵן", "לְתוֹךְ", "חָפְנָיו.", "וְעוֹשִׂין", "מִידָּה", "לְחָפְנָיו.", "וְאֵין", "מְשַׁעֲרִין", "בְּכָל", "חָפְנַיִם.", "אִין", "תֵּימַר.", "חָפְנַיִם", "לֹא", "עָשׂוּ", "אוֹתָן", "כִּכְלִי", "שָׁרֵת", "לַקּוֹדֶּשׁ.", "הָדָא", "אָמְרָה.", "חָפַן", "וָמֵת.", "אָחֵר", "נִכְנַס", "בְּחָפְנָיו.", "אַחֵר", "חוֹפֵן", "וְנוֹתֵן", "לְתוֹךְ", "חָפְנָיו.", "וְאֵין", "עוֹשִׂין", "מִידָּה", "לְחָפְנָיו.", "וּמְשַׁעֲרִין", "בְּכָל", "חָפְנַיִם."]

def questionerHere (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution5.drop 55).take 5 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "שָׁאַל."]) else
  false

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution3.drop 80).take 5 = ["וּדְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל."]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 84).take 1 = ["כִשְׁמוּאֵל."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution3.drop 49).take 6 = ["וּדְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 53).take 2 = ["כְרִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 39).take 5 = ["רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אַתְיָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution5.drop 11).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-simon» then decide ((attribution5.drop 15).take 2 = ["רִבִּי", "סִימוֹן"]) else
  false

theorem repeated : (participant «rabbi-yose-b-chanina» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (((attribution3.drop 45).take 3 = firstName) ∧ ((attribution3.drop 81).take 3 = secondName) ∧ ((attribution3.drop 50).take 3 = alternative) ∧ firstName = secondName ∧ firstName ≠ alternative) := by
  refine ⟨by decide, ?_⟩
  decide
theorem negative : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-simon» = true ∧
     questionerHere «rabbi-yehoshua-b-levi» = true) ∧
    (((attribution5.drop 66).take 8 = positiveClause) ∧ ((attribution5.drop 95).take 9 = negativeClause) ∧ positiveClause.length + 1 = negativeClause.length ∧
    negativeClause.eraseIdx 3 = positiveClause) := by
  refine ⟨by decide, ?_⟩
  decide
theorem recover (v e s m a : Bool) (h : answers «rabbi-yehoshua-b-levi» v e s m a) :
    (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-simon» = true ∧
     questionerHere «rabbi-yehoshua-b-levi» = true) ∧
    (v = m ∧ e = !m ∧ s = e ∧ a = e) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [answers] at h <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
theorem cannotMix (v e s a : Bool) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-simon» = true ∧
     questionerHere «rabbi-yehoshua-b-levi» = true) ∧
    (¬answers «rabbi-yehoshua-b-levi» v e s e a) := by
  refine ⟨by decide, ?_⟩
  intro h
  have t := (recover v e s e a h).2.2.1
  cases e <;> contradiction
theorem editorial (v e s m a : Bool) (h : answers «rabbi-yehoshua-b-levi» v e s m a) :
    (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-simon» = true ∧
     questionerHere «rabbi-yehoshua-b-levi» = true) ∧
    (answers «rabbi-yehoshua-b-levi» v e s (!m) (!a) ↔ False) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro t
    have p := (recover v e s m a h).2.1.symm.trans (recover v e s (!m) (!a) t).2.1
    cases m <;> contradiction
  · exact False.elim

end Talmud.IncenseHands
