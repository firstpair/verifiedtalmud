import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:9. Rav Huna upholds a compelled sale absent a protest. Rav Naḥman denies that the witnesses’ oral retraction defeats the signed document. The challenge works if the protest is treated as merely oral. The answer on 49a gives a written declaration independent force against a written sale. Fix a timely valid protest and compare its presence and absence. -/
namespace Talmud.SigningBothInstruments
open Catalog

def words : List String := ["איני", "והא\"ר", "נחמן", "העדים", "שאמרו", "אמנה", "היו", "דברינו"]
def context48bp7 : List String := ["טאבי", "תלא", "לפאפי", "אכינרא", "וזבין", "חתם", "רבה", "בר", "בר", "חנה", "אמודעא", "ואאשקלתא", "אמר", "רב", "הונא", "מאן", "דחתים", "אמודעא", "שפיר", "חתים", "ומאן", "דחתים", "אאשקלתא", "שפיר", "חתים"]
def context49ap1 : List String := ["אין", "נאמנים", "מודעא", "היו", "דברינו", "אין", "נאמנין"]
def context49ap2 : List String := ["הני", "מילי", "על", "פה", "דלא", "אתי", "על", "פה", "ומרעא", "לשטרא", "אבל", "בשטרא", "אתי", "שטרא", "ומרעא", "לשטרא"]


def survives (signed writtenProtest : Bool) := signed && !writtenProtest

def inPassage (p : Person) : Bool :=
  if p = «tavi-bava-batra-48b» then decide ((context48bp7.drop 0).take 1 = ["טאבי"]) else
  if p = «pafi-bava-batra-48b» then decide ((context48bp7.drop 2).take 1 = ["לפאפי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context48bp7.drop 5).take 5 = ["חתם", "רבה", "בר", "בר", "חנה"]) else
  if p = «rav-huna» then decide ((context48bp7.drop 12).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["והא\"ר", "נחמן"]) else
  false

theorem theObjection (signed : Bool) :
    (inPassage «tavi-bava-batra-48b» = true ∧
     inPassage «pafi-bava-batra-48b» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context49ap1.drop 0).take 2 = ["אין", "נאמנים"] ∧
     (words.drop 3).take 5 = ["העדים", "שאמרו", "אמנה", "היו", "דברינו"]) ∧
    (survives signed false = signed) := by
  refine ⟨by decide, ?_⟩
  cases signed <;> decide

theorem writtenChallenge (signed : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context49ap2.drop 10).take 6 = ["אבל", "בשטרא", "אתי", "שטרא", "ומרעא", "לשטרא"] ∧
     (words.drop 0).take 3 = ["איני", "והא\"ר", "נחמן"]) ∧
    ((survives signed true ≠ survives signed false ↔ signed = true)) := by
  refine ⟨by decide, ?_⟩
  cases signed <;> decide

end Talmud.SigningBothInstruments
