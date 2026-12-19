import VerifiedTalmud.Catalog
/-! 10a:1–3. Rabbi Zeira relates Rabbi Shimon to Rabbi Elazar on delivery. Within the disputed class of foreign signatures the proposed distinction keeps the first opinion’s concern but allows Rabbi Shimon’s exception when the names unmistakably identify the signers and delivery was properly witnessed. Retraction defeats that suggestion. The response filters for a contrast with betrothal. The next line distinguishes the agency relation in the divorce case even where retraction as a general concept is shared. -/
namespace Talmud.NamesAndTheScopeOfRetraction
open Catalog

def paragraph1 : List String := ["איכא", "בינייהו", "שמות", "מובהקין"]
def paragraph2 : List String := ["והא", "חזרה", "דאורייתא", "וקתני"]
def paragraph3 : List String := ["אלא", "כי", "קתני", "מילתא", "דליתא", "בקידושין", "מילתא", "דאיתא", "בקידושין", "לא", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context9bp14 : List String := ["והא", "מדקתני", "סיפא", "ר'", "שמעון", "אומר", "אף", "אלו", "כשירין", "וא\"ר", "זירא", "ירד", "רבי", "שמעון", "לשיטתו", "של", "ר\"א", "דאמר", "עדי", "מסירה", "כרתי", "מכלל", "דתנא", "קמא", "סבר", "לא"]
def context10ap4 : List String := ["והא", "חזרה", "גופה", "איתא", "בקידושין", "בשליחות", "בעל", "כורחה", "דבגירושין", "איתא", "ובקידושין", "ליתא:"]
def accepted (shimon obviousNames validDelivery : Bool) :=
  validDelivery && shimon && obviousNames
def listed (shared coerciveAgency : Bool) := !shared || coerciveAgency
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context9bp14.drop 9).take 2 = ["וא\"ר", "זירא"]) else
  if p = «shimon-bar-yochai» then decide ((context9bp14.drop 12).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context9bp14.drop 15).take 2 = ["של", "ר\"א"]) else
  false

theorem textualCase (n v : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 4 = ["איכא", "בינייהו", "שמות", "מובהקין"]) ∧
    (((context9bp14.drop 17).take 4 = ["דאמר", "עדי", "מסירה", "כרתי"]) ∧ (accepted true n v ≠ accepted false n v ↔ n = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases v <;> decide

theorem consequence (c : Bool) :
    ((words.drop 4).take 3 = ["והא", "חזרה", "דאורייתא"] ∧
     (words.drop 11).take 3 = ["מילתא", "דליתא", "בקידושין"]) ∧
    (((context10ap4.drop 5).take 7 = ["בשליחות", "בעל", "כורחה", "דבגירושין", "איתא", "ובקידושין", "ליתא:"]) ∧ (listed true c ≠ listed false c ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NamesAndTheScopeOfRetraction
